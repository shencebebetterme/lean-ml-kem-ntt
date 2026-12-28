#!/usr/bin/env python3
"""Require every requested theorem in the exact Lean export sent to Nanoda."""

import argparse
import json
import subprocess
import sys
import tempfile


def verify_export(source, requested):
    """Check theorem records by full Lean name, ignoring proof-internal numeric names."""
    wanted = set(requested)
    if not wanted or len(wanted) != len(requested):
        raise ValueError("expected a nonempty list of unique theorem roots")
    header = json.loads(next(source, b"{}"))
    if header.get("meta", {}).get("format", {}).get("version") != "3.1.0":
        raise ValueError("expected lean4export format 3.1.0")
    # Retain components instead of splitting names on dots. A single quoted
    # name «A.B» must not be mistaken for namespace A and declaration B.
    names = {0: ()}
    seen = set()
    for line in source:
        item = json.loads(line)
        if "in" in item:
            key = item["in"]
            if key in names:
                raise ValueError(f"duplicate Lean name index {key}")
            if "str" in item:
                part = item["str"]
                parent = names[part["pre"]]
                names[key] = None if parent is None else (*parent, part["str"])
            else:
                names[key] = None
        if "thm" in item:
            path = names[item["thm"]["name"]]
            if path and all("." not in part for part in path):
                seen.add(".".join(path))
    missing = sorted(wanted - seen)
    if missing:
        raise ValueError("missing theorem records: " + ", ".join(missing))


def export(module, roots, output):
    # In the pinned toolchain a missing root can print a panic, leave a valid
    # partial export and return success. Inspect both channels before replay.
    result = subprocess.run(["lake", "env", "leanexport", module, "--", *roots],
                            stdout=output, stderr=subprocess.PIPE, check=False)
    if result.returncode or result.stderr.strip():
        hint = result.stderr.decode(errors="replace").strip().splitlines()[:2]
        raise ValueError(f"leanexport failed ({result.returncode}) " + " ".join(hint))
    output.seek(0)
    verify_export(output, roots)
    output.seek(0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("config")
    parser.add_argument("roots", nargs="+")
    args = parser.parse_args()
    with tempfile.TemporaryFile() as data:
        try:
            export(args.module, args.roots, data)
        except (KeyError, ValueError) as error:
            sys.exit(f"refusing partial replay: {error}")
        print(f"Confirmed {len(args.roots)} requested theorem records in the Lean export.", flush=True)
        subprocess.run(["lake", "env", "nanoda_bin", args.config], stdin=data, check=True)


if __name__ == "__main__":
    main()
