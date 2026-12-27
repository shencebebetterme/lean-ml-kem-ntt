#!/usr/bin/env python3
"""Write a single offline HTML file using the checked-in trace and viewer."""

import argparse
import base64
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VIEW = ROOT / "docs/trace"
OUTPUT = ROOT / ".build/ntt-explorer.html"


def replace_once(text, marker, value):
    if text.count(marker) != 1:
        raise ValueError(f"unexpected viewer structure at {marker}")
    return text.replace(marker, value)


def bundle():
    html = (VIEW / "index.html").read_text(encoding="utf-8")
    css = (VIEW / "style.css").read_text(encoding="utf-8")
    if "</style" in css.lower():
        raise ValueError("unexpected style terminator")
    html = replace_once(html, '<link href="style.css" rel="stylesheet">', f"<style>{css}</style>")
    blocks, digests = [], []
    for name in ("data.js", "layout.js", "app.js"):
        js = (VIEW / name).read_text(encoding="utf-8")
        if "</script" in js.lower():
            raise ValueError(f"unexpected script terminator in {name}")
        html = replace_once(html, f'  <script defer src="{name}"></script>\n', "")
        digest = base64.b64encode(hashlib.sha256(js.encode()).digest()).decode()
        digests.append(f"'sha256-{digest}'")
        blocks.append(f"<script>{js}</script>")
    html = replace_once(html, "script-src 'self'", "script-src " + " ".join(digests))
    # Inline scripts run immediately. Insert them after their DOM is available.
    return replace_once(html, "</body>", "\n".join(blocks) + "\n</body>")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", nargs="?", type=Path, default=OUTPUT)
    args = parser.parse_args()
    path = args.destination.resolve()
    if path.suffix.lower() != ".html" or path.is_relative_to(VIEW):
        parser.error("choose an .html output outside docs/trace")
    contents = bundle()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(contents, encoding="utf-8", newline="\n")
    print(path)


if __name__ == "__main__":
    main()
