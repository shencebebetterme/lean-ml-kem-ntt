#!/usr/bin/env python3
"""Check that malformed traces fail at the intended gate, including lane order."""

import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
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
    run([], "expected ntt-v1 feature header")
    run([header, table], "missing fwd/zero")
    run([header, table, table], "unexpected or repeated tables/constants")
    run([header, corrupt(table, 3, 17)], "zetas_qinv lane 17")
    run([header, corrupt(fwd, 3, 15)], "fwd/zero len=128 lane 15")
    run([header, corrupt(inv, 7, 63)], "inv/zero len=32 lane 63")
    run([header, corrupt(fwd, -1, 22)], "fwd/zero AVX2 model lane 22")
    run([header, " ".join(inv.split()[:-1])], "inv/zero expected")
    if header.endswith("true"):
        run([header, corrupt(fwd, 16, 31)], "fwd/zero AVX2 len=2 lane 31")
        run([header, corrupt(inv, 13, 129)], "inv/zero AVX2 len=16 lane 129")
        # Simulate a no-AVX2 host and check exactly the same portable records.
        portable = ["ntt-v1 avx2=false"]
        for line in lines[1:]:
            fields = line.split()
            if fields[0] in ("fwd", "inv"):
                fields = fields[:10] + fields[-1:]
            portable.append(" ".join(fields))
        subprocess.run(
            [CHECKER], text=True, check=True, input="\n".join(portable) + "\n", timeout=60
        )


if __name__ == "__main__":
    main()
