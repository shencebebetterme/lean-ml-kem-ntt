#!/usr/bin/env python3
"""Kernel replay for public pre-serialization rows and observed encapsulation bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def unique(items):
    if len(items) != len(dict(items)):
        raise ValueError("duplicate field")
    return dict(items)


def unpack_hex(text, size):
    if not isinstance(text, str) or not re.fullmatch(r"[0-9a-fA-F]{%d}" % (2 * size), text):
        raise ValueError(f"expected {size} hex bytes")
    return bytes.fromhex(text)


def decode(raw):
    data = json.loads(raw.decode("ascii"), object_pairs_hook=unique)
    if not isinstance(data, dict) or data.keys() != {"case", "rho", "public", "rows"}:
        raise ValueError("expected case, rho, public and rows")
    rows = data["rows"]
    if type(data["case"]) is not int or not 1 <= data["case"] < 10**9:
        raise ValueError("expected positive case number")
    if not isinstance(rows, list) or not 2 <= len(rows) <= 4:
        raise ValueError("expected 2 to 4 rows")
    for row in rows:
        if not isinstance(row, list) or len(row) != 256 or any(
                type(v) is not int or not 0 <= v < 3329 for v in row):
            raise ValueError("expected 256 canonical field values in each row")
    return rows, unpack_hex(data["rho"], 32), unpack_hex(data["public"], 384 * len(rows) + 32)


def render(raw):
    rows, rho, public = decode(raw)
    k = len(rows)
    # This external encoder suggests a verdict and first differing byte only.
    packed = b"".join((a | b << 12).to_bytes(3, "little")
                      for row in rows for a, b in zip(row[::2], row[1::2])) + rho
    bad = next((i for i, (a, b) in enumerate(zip(public, packed, strict=True)) if a != b), None)
    definitions = "\n".join(f"def row{i} : Poly := ⟨#{words}, rfl⟩" for i, words in enumerate(rows))
    names = ", ".join(f"row{i}" for i in range(k))
    chunks = [list(public[i:i+64]) for i in range(0, len(public), 64)]
    source = f"""import MlKem.Object.PackingReplay
-- input-sha256 {hashlib.sha256(raw).hexdigest()}
namespace Recorded
open MlKem MlKem.Object MlKem.Object.PackingReplay
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
{definitions}
def data : Vector Poly {k} := ⟨#[{names}], rfl⟩
def rows (i : Fin {k}) : Poly := data[i.val]
def rho : Vector PublicKey.Octet 32 := ⟨#{list(rho)}, rfl⟩
def wire : List Nat := List.flatten {chunks}
"""
    result = {"accepted": bad is None, "rows": k, "bytes": len(public)}
    if bad is None:
        source += """theorem encoded : expected rows rho = wire := by decide +kernel
theorem result (rest : Encoder.Region) :
    observed Encoder.serialize rows rho rest = some wire ∧
    observed SsePack.serialize rows rho rest = some wire := by
  rw [← encoded]
  exact both_encoders rows rho rest (by decide) (by decide)
"""
    else:
        result.update(first=bad, actual=public[bad], expected=packed[bad])
        source += f"""theorem first :
    (expected rows rho).take {bad} = wire.take {bad} ∧
    (expected rows rho)[{bad}]? = some {packed[bad]} ∧ wire[{bad}]? = some {public[bad]} := by
  decide +kernel
theorem result (rest : Encoder.Region) :
    observed Encoder.serialize rows rho rest ≠ some wire ∧
    observed SsePack.serialize rows rho rest ≠ some wire := by
  obtain ⟨a,b⟩ := both_encoders rows rho rest (by decide) (by decide)
  have h : expected rows rho ≠ wire := by
    intro same
    have eq := first.2.1
    rw [same, first.2.2] at eq
    contradiction
  simp [a,b,h]
"""
    return (source + "end Recorded\n").encode(), result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--write", type=Path)
    group.add_argument("--verify", type=Path)
    args = cli.parse_args()
    try:
        raw = args.input.read_bytes()
        if len(raw) > 65536:
            raise ValueError("record exceeds 64 KiB")
        source, result = render(raw)
        if args.verify and args.verify.read_bytes() != source:
            raise ValueError("certificate mismatch")
        subprocess.run(["lake", "env", "lean", "-s64000", "-DwarningAsError=true", "--stdin"],
                       cwd=ROOT, check=True, input=source, stdout=sys.stderr,
                       env=dict(os.environ, LEAN_NUM_THREADS="4"))
        if args.write:
            with args.write.open("xb") as output:
                output.write(source)
        print(json.dumps(result, sort_keys=True))
        return int(not result["accepted"])
    except (OSError, ValueError, RecursionError, subprocess.CalledProcessError) as exc:
        print(exc, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
