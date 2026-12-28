#!/usr/bin/env python3
"""Verify or regenerate the viewer from the same complete quick suite as CI."""

import argparse
import json
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "docs/trace/data.js"
PREFIX = "// Generated with scripts/trace.py from checked public records.\nglobalThis.nttTrace = "


def export():
    records = subprocess.check_output([ROOT / "interop/target/release/ntt-oracle"], timeout=45)
    report = subprocess.check_output(
        [ROOT / ".lake/build/bin/compare", "--viewer"], input=records, timeout=120
    )
    return json.loads(report)


def render(data):
    return PREFIX + json.dumps(data, separators=(",", ":"), sort_keys=True) + ";\n"


def check_capture(data, text):
    if not text.startswith(PREFIX) or not text.endswith(";\n"):
        raise ValueError("malformed viewer dataset")
    saved = json.loads(text[len(PREFIX):-2])
    if text != render(saved):
        raise ValueError("noncanonical viewer dataset")
    fresh = all(r["avx2Rust"] is not None for r in data["records"])
    if not fresh:
        # Compare historical hardware observations directly against the fresh
        # model. Never write a model value into a measured field.
        for previous, current in zip(saved["records"], data["records"], strict=True):
            if current.pop("avx2Rust") is not None:
                raise ValueError("inconsistent capture mode")
            if previous.pop("avx2Rust") != current["avx2Lean"]:
                raise ValueError(f"saved SIMD mismatch for {current['label']}")
    if render(data) != render(saved):
        raise ValueError("viewer data differs from the checked records")
    return fresh


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    data = export()
    records = data["records"]
    if len(records) != 8 or len({r["label"] for r in records}) != len(records):
        raise ValueError("unexpected viewer case manifest")
    if args.check:
        if check_capture(data, DATA.read_text()):
            print("Viewer verified fresh AVX2 hardware values.")
        else:
            print("AVX2 unavailable. Replayed saved hardware values against Lean.")
        print("Viewer matched 8 public traces across both directions and all seven stages.")
    else:
        if any(row["avx2Rust"] is None for row in records):
            raise SystemExit("regenerating the hardware capture requires an AVX2 host")
        DATA.write_text(render(data))
        print(f"Wrote {DATA.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
