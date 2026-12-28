#!/usr/bin/env python3
"""Controls on public vectors only. Run after scripts/keys.py builds both readers."""

import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from keys import LEAN, RUST, compare, record, require, run, sample, short_set, unpack


def rejected(exe, payload, reason):
    r = subprocess.run([exe], input=payload, capture_output=True, text=True, check=False)
    require(r.returncode != 0 and not r.stdout and reason in r.stderr, f"expected {reason}")


def changed(case, records, counts):
    lines = run(LEAN, "".join(records))
    for line, n, expected in zip(lines, counts, (0, 0, len(case.ek)-1), strict=True):
        result = unpack(line, case.tc, False)
        diff = [i for i, (x, y) in enumerate(zip(case.ek, result, strict=True)) if x != y]
        require(len(diff) == n and diff[0] == expected, "unexpected byte differences")
        require(n == 1 or diff[-1] < 384*case.k, "rho changed with row data")
        try:
            compare(result, case, "control")
        except ValueError as e:
            require(f"byte {expected} (" in str(e), "wrong mismatch diagnostic")
        else:
            raise ValueError("accepted a changed public key")
    print(f"tcId {case.tc} · changed bytes with transposed matrix / zero error / rho edit: {counts}")


def main():
    cases = short_set()
    for c, counts in zip(cases, [(765, 764, 1), (1148, 1145, 1), (1529, 1527, 1)], strict=True):
        k = c.k
        rho, polys = sample(c)
        transpose = [polys[j*k+i] for i in range(k) for j in range(k)] + polys[k*k:]
        no_error = polys[:-k] + [[0]*256]*k
        last = rho[:-1] + bytes([rho[-1] ^ 1])
        changed(c, [record(c, rho, transpose), record(c, rho, no_error),
                    record(c, last, polys)], counts)

    c = cases[0]
    rho, p = sample(c)
    rejected(LEAN, record(c, rho[:-1], p), "expected 32 entries")
    rejected(LEAN, record(c, [256, *rho[1:]], p), "word outside [0,256)")
    rejected(LEAN, record(c, rho, p[:-1]), "bad polynomial count")
    rejected(LEAN, record(c, rho, [p[0][:-1], *p[1:]]), "expected 256 entries")
    rejected(LEAN, record(c, rho, [[3329, *p[0][1:]], *p[1:]]), "word outside [0,3329)")
    rejected(RUST, f"1 2 {c.d.hex()}\n", "expected a 64-byte test seed")
    print("Rejected six malformed inputs at the expected checks.")


if __name__ == "__main__":
    main()
