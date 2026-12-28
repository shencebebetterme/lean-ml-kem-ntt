#!/usr/bin/env python3
"""Render the 256 observed output positions from the compiled Lean demo."""

import argparse
import json
import subprocess

from prepare import ROOT


def render(data):
    original, edited = data["original"], data["edited"]
    changed = [i for i, (a, b) in enumerate(zip(original, edited, strict=True)) if a != b]
    if (len(original) != 256 or data["basis"] != 256 or changed != data["changed"]
            or changed != list(range(2, 256, 4))):
        raise ValueError("unexpected witness output")
    elements = []
    for i in range(256):
        x, y = 680 + 16*(i % 16), 39 + 16*(i // 16)
        if i in changed:
            elements.append(f'<rect x="{x-5}" y="{y-5}" width="10" height="10" rx="2" fill="#ffbd70"/>')
        else:
            elements.append(f'<circle cx="{x}" cy="{y}" r="3.1" fill="#506477"/>')
    points = "\n".join(elements)
    baseline, observed = original[2], edited[2]
    return f'''<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 960 322" role="img" aria-labelledby="title desc">
<title id="title">One synthetic edit in the inverse transform</title>
<desc id="desc">All 256 unit inputs agree. Setting only input 2 to 161 changes outputs 2, 6 and every fourth position through 254. Output 2 changes from {baseline} to {observed}.</desc>
<rect width="960" height="322" rx="15" fill="#101e2c"/>
<g font-family="Arial, Helvetica, sans-serif" fill="#f5f8fc">
<text x="37" y="47" fill="#7de3cd" font-size="15" font-weight="700" letter-spacing="2.4">INVERSE NTT  /  TABLE EDIT</text>
<text x="35" y="110" font-size="54" font-weight="700">1628 <tspan fill="#8199b0">→</tspan> 1629</text>
<text x="38" y="157" font-size="24">All 256 unit inputs still agree.</text>
<text x="38" y="193" font-size="24">On 161 · X², <tspan fill="#ffbd70" font-weight="700">{len(changed)} outputs change.</tspan></text>
<path d="M38 220H602" stroke="#334557"/>
<text x="38" y="267" fill="#bbcedb" font-size="20" font-family="monospace">output[2]</text>
<text x="176" y="268" font-size="27" font-weight="700">{baseline} <tspan fill="#8199b0">→</tspan> <tspan fill="#ffbd70">{observed}</tspan></text>
<text x="600" y="268" fill="#bbcedb" font-size="17" text-anchor="end">16 × 16 coefficients</text>
</g>
{points}
<rect x="704.5" y="31.5" width="15" height="15" rx="3" fill="none" stroke="#fff" stroke-width="1.6"/>
</svg>
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    result = subprocess.check_output([ROOT / ".lake/build/bin/witness", "--json"], text=True)
    data = json.loads(result)
    figure = render(data)
    path = ROOT / "docs" / "witness.svg"
    if args.check:
        if path.read_text() != figure:
            raise SystemExit("stale docs/witness.svg, run python3 scripts/figure.py")
        print("All 256 basis inputs match. The edited table changes 64 coefficients on 161 · X².")
    else:
        path.write_text(figure)


if __name__ == "__main__":
    main()
