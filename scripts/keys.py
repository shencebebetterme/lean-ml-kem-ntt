#!/usr/bin/env python3
"""Check the public bytes of KeyGen against a pinned NIST ACVP vector set."""

import argparse
import hashlib
import json
import subprocess
import time
from dataclasses import dataclass
from http.client import IncompleteRead
from urllib.error import HTTPError, URLError
from urllib.request import urlopen

from object_code import BUILD, ROOT, SSE_BUILD, TARGET, archive

REV = "3adf0837732eab0f801b387692b2db2166687208"
FOLDER = "ML-KEM-keyGen-FIPS203"
URL = f"https://raw.githubusercontent.com/usnistgov/ACVP-Server/{REV}/gen-val/json-files/{FOLDER}"
SHA256 = {
    "prompt": "41fba17a98bd1f1964b0aadc5ea0c719a25c2a147a953a8671e55a5008363fec",
    "expectedResults": "f88e02c023e01202529f4701fcfd81426ba6a074c0d2a64df044fbadf01e170f",
}
PREVIEW = ROOT / "tests" / "keys.json"
RUST = BUILD / "object" / TARGET / "release" / "public"
LEAN = ROOT / ".lake" / "build" / "bin" / "keys"


def require(cond, message):
    if not cond:
        raise ValueError(message)


def download(role):
    for attempt in range(5):
        try:
            with urlopen(f"{URL}/{role}.json", timeout=45) as response:
                return response.read()
        except (URLError, TimeoutError, ConnectionError, IncompleteRead) as exc:
            if isinstance(exc, HTTPError) and exc.code not in (408, 429, 500, 502, 503, 504):
                raise
            if attempt == 4:
                raise
            time.sleep(2**attempt)


def groups(role):
    path = BUILD / "acvp" / f"{FOLDER}.{role}.json"
    data = path.read_bytes() if path.is_file() else download(role)
    require(hashlib.sha256(data).hexdigest() == SHA256[role], f"SHA-256 mismatch for {path}")
    if not path.is_file():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    doc = json.loads(data)
    result = doc.pop("testGroups")
    require(doc == dict(vsId=42, algorithm="ML-KEM", mode="keyGen", revision="FIPS203",
                        isSample=False), "unexpected ACVP header")
    return result


@dataclass(frozen=True)
class Case:
    tc: int
    k: int
    d: bytes
    z: bytes
    ek: bytes

    def __post_init__(self):
        require(self.k in (2, 3, 4) and (self.tc-1)//25 == self.k-2, "bad test id")
        require(len(self.d) == len(self.z) == 32 and len(self.ek) == 384*self.k+32, "bad size")


def full_set():
    prompts, results = groups("prompt"), groups("expectedResults")
    for k, g, a in zip(range(2, 5), prompts, results, strict=True):
        require(g["tgId"] == a["tgId"] == k-1 and g["testType"] == "AFT" and
                g["parameterSet"] == f"ML-KEM-{256*k}", "unexpected ACVP group")
        for i, p, r in zip(range(25), g["tests"], a["tests"], strict=True):
            tc = 25*(k-2) + i + 1
            require(p["tcId"] == r["tcId"] == tc, "unexpected ACVP case")
            yield Case(tc, k, bytes.fromhex(p["d"]), bytes.fromhex(p["z"]), bytes.fromhex(r["ek"]))


def preview(cases):
    data = [dict(tc=c.tc, k=c.k, d=c.d.hex(), z=c.z.hex(), ek=c.ek.hex()) for c in cases[::25]]
    return json.dumps(data, indent=2) + "\n"


def short_set():
    cases = [Case(c["tc"], c["k"], *(bytes.fromhex(c[key]) for key in ("d", "z", "ek")))
             for c in json.loads(PREVIEW.read_text())]
    require([c.tc for c in cases] == [1, 26, 51], "unexpected preview cases")
    return cases


def matrix_entry(seed):
    """SampleNTT. Request more XOF output if the current prefix is insufficient."""
    xof = hashlib.shake_128(seed)
    size = 504
    while True:
        buf = xof.digest(size)
        words = []
        for i in range(0, size, 3):
            pair = int.from_bytes(buf[i:i+3], "little")
            for x in (pair & 4095, pair >> 12):
                if x < 3329:
                    words.append(x)
                    if len(words) == 256:
                        return words
        size += 168


def cbd(sigma, nonce, eta):
    """Each coefficient uses two adjacent groups of eta bits, low bits first."""
    data = hashlib.shake_256(sigma + bytes([nonce])).digest(64*eta)
    n, mask = int.from_bytes(data, "little"), (1 << eta) - 1
    output = []
    for _ in range(256):
        output.append(((n & mask).bit_count() - ((n >> eta) & mask).bit_count()) % 3329)
        n >>= 2*eta
    return output


def sample(case):
    k = case.k
    expanded = hashlib.sha3_512(case.d + bytes([k])).digest()
    rho, sigma = expanded[:32], expanded[32:]
    matrix = [matrix_entry(rho + bytes([j, i])) for i in range(k) for j in range(k)]
    vectors = [cbd(sigma, n, 3 if k == 2 else 2) for n in range(2*k)]
    return rho, matrix + vectors


def record(c, rho, polys):
    fields = [",".join(map(str, xs)) for xs in [rho, *polys]]
    return f"{c.tc} {c.k} " + " ".join(fields) + "\n"


def run(exe, text):
    return subprocess.check_output([exe], input=text, text=True, cwd=ROOT).splitlines()


def unpack(line, tc, rust):
    case, encoded = line.split(" ")
    require(case == str(tc), f"expected case {tc}")
    return bytes.fromhex(encoded) if rust else bytes(map(int, encoded.split(",")))


def compare(got, case, label):
    require(len(got) == len(case.ek), f"case {case.tc} {label} length")
    for i, (a, b) in enumerate(zip(got, case.ek, strict=True)):
        if a != b:
            region = f"row {i//384}, pair {i%384//3}" if i < case.k*384 else "rho"
            raise ValueError(f"case {case.tc} {label} byte {i} ({region}) differs")


def verify(cases, both):
    # Neither implementation receives the expected public key. Only the
    # RustCrypto CLI receives the 64-byte published test seed.
    raw = "".join(f"{c.tc} {c.k} {(c.d+c.z).hex()}\n" for c in cases)
    clients = [("RustCrypto built with Rust 1.94.0", RUST)]
    if both:
        archive(sse=True)
        clients.append(("RustCrypto built with Rust 1.95.0", SSE_BUILD / TARGET / "release" / "public"))
    for label, path in clients:
        for c, a in zip(cases, run(path, raw), strict=True):
            compare(unpack(a, c.tc, True), c, label)
        print(f"{label} matched all {len(cases)} public keys.")
    lean = run(LEAN, "".join(record(c, *sample(c)) for c in cases))
    for c, b in zip(cases, lean, strict=True):
        compare(unpack(b, c.tc, False), c, "Lean")
    rows = sum(c.k for c in cases)
    count = sum(len(c.ek) for c in cases)
    print(f"ACVP vsId 42 · {len(cases)} encapsulation keys, {rows} rows, {count:,} public bytes")
    print("Both Lean clients agree with ACVP and the coefficient specification.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="verify the entire pinned vector set")
    parser.add_argument("--both", action="store_true", help="run public clients from Rust 1.94.0 and 1.95.0")
    args = parser.parse_args()
    cases = list(full_set()) if args.all else short_set()
    if args.all:
        require(preview(cases) == PREVIEW.read_text(), "preview differs from ACVP")
    subprocess.run(["lake", "build", "keys"], cwd=ROOT, check=True)
    archive()
    verify(cases, args.both)


if __name__ == "__main__":
    main()
