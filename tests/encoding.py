"""Check public record provenance, packaging and strict replay."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "examples"


class Encoding(unittest.TestCase):
    def cli(self, *args, status=0):
        result = subprocess.run([sys.executable, ROOT / "scripts/encoding.py", *args],
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stdout + result.stderr)
        return result.stderr if status == 2 else json.loads(result.stdout)

    def test_wires(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for tc in json.loads((ROOT / "tests/keys.json").read_bytes()):
                rank = tc["k"]
                path = DATA / f"encoding{rank}.json"
                obj = json.loads(path.read_bytes())
                self.assertEqual((obj["case"], obj["public"]), (tc["tc"], tc["ek"]))
                proof = folder / f"Encoding{rank}.lean"
                self.assertEqual(self.cli(path, "--write", proof),
                                 dict(accepted=True, rows=rank, bytes=384*rank+32))
            wrong = self.cli(DATA / "changed-tail.json", status=1)
            self.assertEqual((wrong["first"], wrong["actual"], wrong["expected"]), (799, 200, 201))
            correct = DATA / "encoding2.json"
            self.assertIn("certificate mismatch", self.cli(correct, "--verify", proof, status=2))
            proof = folder / "Encoding2.lean"
            self.cli(correct, "--verify", proof)
            changed = folder / "edit.json"
            changed.write_bytes(correct.read_bytes() + b"\n")
            self.assertIn("certificate mismatch", self.cli(changed, "--verify", proof, status=2))
            proof.write_bytes(proof.read_bytes() + b"-- edited\n")
            self.assertIn("certificate mismatch", self.cli(correct, "--verify", proof, status=2))
            record = json.loads(correct.read_bytes())
            record["rows"][0][0] ^= 1
            changed.write_text(json.dumps(record))
            self.assertEqual(self.cli(changed, status=1)["first"], 0)
            for x in [False, 1.0, -1, 3329]:
                record["rows"][0][0] = x
                changed.write_text(json.dumps(record))
                self.cli(changed, status=2)
            changed.write_bytes(b'{"case":1,' + correct.read_bytes()[1:])
            self.assertIn("duplicate field", self.cli(changed, status=2))


if __name__ == "__main__":
    unittest.main()
