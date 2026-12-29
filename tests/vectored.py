"""Offline file replay, fresh Linux capture and certificate controls."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
EXAMPLES = ROOT / "examples" / "vectored"
ISSUER = ROOT / "scripts" / "vectored.py"
CAPTURE = ROOT / "scripts" / "capture_vectored.py"
BODY = dict(accepted=True, reason="ok", payloadBytes=800, fileBytes=802, fileDifferences=0,
            writeCounts=[743, 59], readCounts=[1, 410, 391, 0], unusedReadBytes=24)
EXPECTED = {
    "body": BODY,
    "header": dict(accepted=True, reason="ok", payloadBytes=1184, fileBytes=1186, fileDifferences=0,
                   writeCounts=[1, 1185], readCounts=[1, 410, 410, 365, 0], unusedReadBytes=50),
    "retry": dict(BODY, accepted=False, reason="write_bytes", call=1, fileDifferences=27,
                  firstFileDifference=743, expectedByte=174, actualByte=129),
}


def call(offset, count, *buffers):
    return dict(offset=offset, count=count, buffers=list(buffers))


def small():
    return dict(schema="vectored-v1", payload="a500ff", file="0003a500ff",
                writes=[call(0, 1, "0003", "", "a5"), call(1, 4, "03a5", "00ff")],
                reads=[call(0, 2, "00", "", "03"), call(2, 3, "a500", "ffa5", "a5"), call(5, 0, "a5")])


class Vectored(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def cli(self, *args, status=0):
        run = subprocess.run([sys.executable, "-S", ISSUER, *args], cwd=self.tmp, capture_output=True, text=True)
        self.assertEqual(run.returncode, status, run.stdout + run.stderr)
        if status == 2:
            self.assertFalse(run.stdout)
            return run.stderr
        return json.loads(run.stdout)

    def mismatch(self, path, proof):
        before = proof.read_bytes()
        self.assertIn("certificate mismatch", self.cli(path, "--verify", proof, status=2))
        self.assertEqual(proof.read_bytes(), before)

    @unittest.skipUnless(sys.platform.startswith("linux") and hasattr(os, "pwritev"), "Linux capture")
    def test_recapture(self):
        fresh = self.tmp / "fresh"
        cmd = [sys.executable, "-S", CAPTURE, fresh]
        subprocess.run(cmd, check=True, cwd=self.tmp)
        self.assertEqual(sorted(p.stem for p in fresh.iterdir()), sorted(EXPECTED))
        self.assertEqual(subprocess.run(cmd, capture_output=True, cwd=self.tmp).returncode, 2)
        for path in fresh.iterdir():
            self.assertEqual(path.read_bytes(), (EXAMPLES / path.name).read_bytes())

    @unittest.skipUnless(sys.platform.startswith("linux") and hasattr(os, "pwritev"), "Linux capture")
    def test_every_short_write(self):
        # Compare the Python adapter, the executable Lean checker and
        # the independently observed file at every split point.
        # The three published recordings get separate kernel replays below.
        import resource
        from scripts import capture_vectored, vectored

        records = tempfile.TemporaryFile()
        self.addCleanup(records.close)
        before = resource.getrlimit(resource.RLIMIT_FSIZE)
        positive = negative = 0
        for name in capture_vectored.PUBLIC_RECORDS:
            payload = capture_vectored.public(name)
            frame = len(payload).to_bytes(2, "big") + payload
            ends = [2, 258, 514, len(frame) - 32, len(frame)]
            for cut in range(1, len(frame)):
                for faulty in (False, True):
                    if faulty and cut in ends:
                        continue  # no partially consumed vector to rebase
                    trace = capture_vectored.record(payload, cut, faulty)
                    self.assertEqual(resource.getrlimit(resource.RLIMIT_FSIZE), before)
                    actual = bytes.fromhex(trace["file"])
                    raw = json.dumps(trace).encode()
                    metrics = vectored.measure(vectored.decode(raw))
                    verdict = b"true" if actual == frame else b"false"
                    records.write(b"[" + verdict + b"," + raw + b"]\n")
                    self.assertEqual(metrics["writeCounts"], [cut, len(frame) - cut])
                    self.assertEqual(metrics["accepted"], actual == frame)
                    if faulty:
                        end = next(i for i in ends if i > cut)
                        self.assertEqual(actual, frame[:cut] + frame[cut - 1:end - 1] + frame[end:])
                        self.assertEqual(metrics["reason"], "write_bytes")
                        self.assertEqual(metrics["call"], 1)
                        negative += 1
                    else:
                        self.assertEqual(actual, frame)
                        positive += 1
        self.assertEqual((positive, negative), (1986, 1978))
        records.seek(0)
        sweep = subprocess.run(["lake", "env", "lean", "--trust=0", "-DwarningAsError=true",
                                "--run", "tests/VectoredSweep.lean"],
                               stdin=records, cwd=ROOT, text=True, capture_output=True)
        self.assertEqual(sweep.returncode, 0, sweep.stdout + sweep.stderr)
        self.assertEqual(sweep.stdout.strip(), "1986 1978")

    def test_observations(self):
        for name, metrics in EXPECTED.items():
            record = json.loads((EXAMPLES / f"{name}.json").read_bytes())
            source = "encoding3.json" if name == "header" else "encoding2.json"
            self.assertEqual(record["payload"], json.loads((ROOT / "examples" / source).read_bytes())["public"])
            payload = bytes.fromhex(record["payload"])
            frame = len(payload).to_bytes(2, "big") + payload
            stored = bytes.fromhex(record["file"])
            changed = [i for i, pair in enumerate(zip(frame, stored, strict=True)) if pair[0] != pair[1]]
            self.assertEqual(changed, list(range(743, 770)) if name == "retry" else [])
            if name == "retry":
                self.assertEqual(stored[743:770], frame[742:769])
            for phase in ("writes", "reads"):
                copied = bytearray()
                for c in record[phase]:
                    self.assertEqual(c["offset"], len(copied))
                    data = bytes.fromhex("".join(c["buffers"]))
                    if phase == "reads":
                        self.assertEqual(data[c["count"]:], b"\xa5" * (len(data) - c["count"]))
                    copied += data[:c["count"]]
                self.assertEqual(copied, stored)
                self.assertEqual(len(copied), metrics["fileBytes"])

    def test_certificates(self):
        for name, metrics in EXPECTED.items():
            path = EXAMPLES / f"{name}.json"
            proof = self.tmp / f"{name}.lean"
            status = int(not metrics["accepted"])
            self.assertEqual(self.cli(path, "--write", proof, status=status), metrics)
            self.assertIn(hashlib.sha256(path.read_bytes()).hexdigest(), proof.read_text())
            relocated = self.tmp / path.name
            relocated.write_bytes(path.read_bytes())
            self.assertEqual(self.cli(relocated, "--verify", proof, status=status), metrics)
            relocated.write_bytes(path.read_bytes() + b"\n")
            self.mismatch(relocated, proof)
            alternate = self.tmp / "formatted.lean"
            self.assertEqual(self.cli(relocated, "--write", alternate, status=status), metrics)
            self.mismatch(path, alternate)
            alternate.unlink()
        self.assertEqual(self.cli(EXAMPLES / "retry.json", status=1), EXPECTED["retry"])
        for name in EXPECTED:
            for other in EXPECTED:
                if name != other:
                    self.mismatch(EXAMPLES / f"{name}.json", self.tmp / f"{other}.lean")
        marker = self.tmp / "executed"
        for name in ("body", "retry"):
            source = (self.tmp / f"{name}.lean").read_bytes()
            candidate = self.tmp / "modified.lean"
            for raw in (source[:-1], source + f'\n#eval IO.FS.writeFile "{marker}" "ran"\n'.encode()):
                candidate.write_bytes(raw)
                self.mismatch(EXAMPLES / f"{name}.json", candidate)
                self.assertFalse(marker.exists())

    def test_boundaries(self):
        path = self.tmp / "trace.json"
        path.write_text(json.dumps(small()))
        self.assertTrue(self.cli(path)["accepted"])
        for n in (0, 255, 256, 257):
            payload = (b"\x00\xa5\xff" * 86)[:n]
            frame = n.to_bytes(2, "big") + payload
            record = dict(schema="vectored-v1", payload=payload.hex(), file=frame.hex(),
                          writes=[call(0, 1, frame.hex()), call(1, n + 1, frame[1:].hex())],
                          reads=[call(0, n + 2, "", frame.hex() + "a5")])
            path.write_text(json.dumps(record))
            self.assertTrue(self.cli(path)["accepted"])
            if n == 256:
                # The same length and complete copies, with a little-endian header.
                record["file"] = n.to_bytes(2, "little").hex() + record["payload"]
                record["writes"] = [call(0, n + 2, record["file"])]
                record["reads"] = copy.deepcopy(record["writes"])
                path.write_text(json.dumps(record))
                self.assertEqual(self.cli(path, status=1)["firstFileDifference"], 0)

    def test_diagnostics(self):
        path = self.tmp / "trace.json"
        edits = [
            ("writes", 1, "offset", 0, "write_offset"),
            ("writes", 0, "count", 0, "write_count"),
            ("writes", 0, "count", 4, "write_count"),
            ("writes", 0, "buffers", ["0003", "", "00"], "write_bytes"),  # outside returned prefix
            ("writes", 1, "count", 3, "write_incomplete"),
            ("reads", 0, "offset", 1, "read_offset"),
            ("reads", 1, "count", 2, "read_count"),
            ("reads", 1, "buffers", ["a501", "ffa5", "a5"], "read_bytes"),
            ("reads", 1, "buffers", ["a500", "ffa5", "00"], "read_tail"),
            ("reads", 2, "buffers", ["00"], "read_tail"),  # zero returned bytes
        ]
        for phase, index, key, value, reason in edits:
            with self.subTest(reason=reason):
                record = small()
                record[phase][index][key] = value
                path.write_text(json.dumps(record))
                self.assertEqual(self.cli(path, status=1)["reason"], reason)
        for field, value, reason in (("file", "0003a500", "file_bytes"), ("file", "0003a500ffaa", "file_bytes"),
                                     ("reads", [], "read_incomplete"), ("writes", [], "write_incomplete")):
            path.write_text(json.dumps(dict(small(), **{field: value})))
            self.assertEqual(self.cli(path, status=1)["reason"], reason)

    def test_bad_input(self):
        path, proof = self.tmp / "input", self.tmp / "never.lean"
        raw = json.dumps(small()).encode()
        for malformed in (b'{"file":"",' + raw[1:], raw.replace(b"0,", b"NaN,", 1), b"[]", b"\xff",
                          raw.ljust(65537, b" "), b"[" * 5000 + b"]" * 5000):
            path.write_bytes(malformed)
            self.cli(path, "--write", proof, status=2)
        for field, value in (("schema", "vectored-v2"), ("extra", 0), ("payload", False),
                             ("payload", "f"), ("file", "00 ff"), ("payload", "00" * 2049),
                             ("file", "00" * 4097), ("reads", [call(0, 0, "")] * 17),
                             ("writes", [call(0, 1, *(["00"] * 17))]), ("writes", [call(0, 1)]),
                             ("reads", [call(0, 0, "00" * 4096), call(0, 0, "00" * 2049)]),
                             *(("reads", [call(0, c, "00")]) for c in (-1, 65536, True, 1.0, "1"))):
            path.write_text(json.dumps(dict(small(), **{field: value})))
            self.cli(path, "--write", proof, status=2)
        self.assertFalse(proof.exists())


if __name__ == "__main__":
    unittest.main()
