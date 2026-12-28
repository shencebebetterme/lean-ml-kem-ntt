#!/usr/bin/env python3
"""Check that malformed traces fail at the intended gate, including lane order."""

import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.trace import DATA, check_capture

ORACLE = ROOT / "interop/target/release/ntt-oracle"
CHECKER = ROOT / ".lake/build/bin/compare"


def run(lines, diagnostic):
    result = subprocess.run(
        [CHECKER], text=True, capture_output=True, input="\n".join(lines) + "\n", timeout=60
    )
    output = result.stdout + result.stderr
    if result.returncode != 1 or diagnostic not in output:
        raise RuntimeError(f"expected rejection at {diagnostic!r}, got {result.returncode}: {output}")
    print(f"Rejected at {diagnostic}")


def corrupt(row, field, lane):
    fields = row.split()
    xs = fields[field].split(",")
    xs[lane] = str(int(xs[lane]) + 1)
    fields[field] = ",".join(xs)
    return " ".join(fields)


def main():
    lines = subprocess.check_output([ORACLE], text=True, timeout=30).splitlines()
    header, table, fwd, inv = lines[:4]
    run([], "expected ntt-v3 feature header")
    run([header, table], "missing fwd/zero")
    run([header, table, table], "unexpected or repeated tables/constants")
    run([header, corrupt(table, 3, 17)], "zetas_qinv lane 17")
    run([header, corrupt(fwd, 3, 15)], "fwd/zero len=128 lane 15")
    run([header, corrupt(inv, 7, 63)], "inv/zero len=32 lane 63")
    run([header, corrupt(fwd, -1, 22)], "fwd/zero AVX2 model lane 22")
    run([header, " ".join(inv.split()[:-1])], "inv/zero expected")
    mac = next(line for line in lines if line.startswith("mac4 wrap "))
    run([header, " ".join(mac.split()[:-1])], "mac4/wrap expected MAC and dot")
    run([header, corrupt(mac, -2, 23)], "mac4/wrap machine lane 23")
    run([header, corrupt(mac, -1, 0)], "mac4/wrap schoolbook dot lane 0 Lean 3325, Rust 3326")
    if header.endswith("true"):
        run([header, " ".join(table.split()[:-1])], "shuffle capture count")
        run([header, corrupt(table, 8, 127)], "shuffle split lane 127")
        run([header, corrupt(fwd, 16, 31)], "fwd/zero AVX2 len=2 lane 31")
        run([header, corrupt(inv, 13, 129)], "inv/zero AVX2 len=16 lane 129")
        # Simulate a no-AVX2 host and check exactly the same portable records.
        portable = ["ntt-v3 avx2=false"]
        for line in lines[1:]:
            fields = line.split()
            if fields[0] == "tables":
                fields = fields[:6]
            if fields[0] in ("fwd", "inv"):
                fields = fields[:10] + fields[-1:]
            portable.append(" ".join(fields))
        report = subprocess.check_output(
            [CHECKER, "--viewer"], text=True, input="\n".join(portable) + "\n", timeout=60
        )
        if check_capture(json.loads(report), DATA.read_text()):
            raise RuntimeError("portable-only simulation reported fresh SIMD measurements")
        print("Simulated portable-only host. Replayed saved AVX2 values against Lean.")
        # No measured SIMD lanes are present here. A changed model must still fail.
        altered = json.loads(report)
        altered["records"][0]["avx2Lean"][0][0] += 1
        try:
            check_capture(altered, DATA.read_text())
        except ValueError as exc:
            if "saved SIMD mismatch" not in str(exc):
                raise
            print(f"Rejected at {exc}")
        else:
            raise RuntimeError("accepted inconsistent historical SIMD data")


if __name__ == "__main__":
    main()
