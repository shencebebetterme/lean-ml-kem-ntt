#!/usr/bin/env python3
"""Check a compiler change using both pinned builds and the same Lean arithmetic."""

import struct
import tempfile
from pathlib import Path

from elf import collector, export, patch, prepare, verify
from linked import CLIENT, locate, symbol

SSE = collector.SSE_BUILD / collector.TARGET / "release" / "public"
PREFIX = "6ml_kem3pke22EncryptionKey$LT$P$GT$8to_bytes"


def check_counts(rows, tag, expected):
    pieces = [line.split("\t")[1] for line in rows.splitlines() if line.startswith(tag + "\t")]
    measured = len(pieces), sum(len(row.split(",")) for row in pieces)
    collector.require(measured == expected, f"{tag} instruction or byte count changed: {measured}")


def controls(rows):
    raw = SSE.read_bytes()
    p2, p3, p4 = [symbol(PREFIX, size, SSE) for size in (623, 847, 1135)]
    k2, k3, k4 = [locate(raw, addr)[0] for addr in (p2, p3, p4)]
    disp, = struct.unpack_from("<i", raw, k2+0x4C)
    mask, _, _ = locate(raw, p2+0x50+disp)
    with tempfile.TemporaryDirectory() as directory:
        copy = Path(directory) / "fixture.elf"

        def reject(data, diagnostic):
            copy.write_bytes(data)
            verify(copy, rows, diagnostic, linked=True, sse=True)

        # A vector constant and a misaligned reference to it. Keep every
        # copy as data and check the first error before interpreting rows.
        reject(patch(raw, mask, "B", raw[mask] ^ 1), "sse 623 +0x48 referenced words differ")
        reject(patch(raw, k2+0x4C, "<i", disp+2), "sse 623 +0x48 expected an aligned 16-byte mask")
        # Counter reset, PSHUFD, hoisted pointer, loop edge and suffix.
        for at, new, label in [(k2+0x130, 0xED, "sse 623 +0x12e"),
                               (k3+0x56, 0x54, "sse 847 +0x52"),
                               (k3+0xB4, 4, "sse 847 +0xb0"),
                               (k4+0x3D2, 0x7B, "sse 1135 +0x3d0"),
                               (k4+0x443, 1, "rho 1135 +0x43f")]:
            reject(patch(raw, at, "B", new), label+" instruction bytes or boundary differ")


def main():
    old, arithmetic = prepare()
    new = collector.archive(sse=True)
    collector.sync(collector.collect(new), check=True)
    scalar, sse = export("--linked"), export("--linked-sse")
    check_counts(scalar, "encode", (197, 815))
    check_counts(sse, "sse", (285, 1341))
    for name, rlib, exe, rows, wide in [("1.94.0", old, CLIENT, scalar, False),
                                        ("1.95.0", new, SSE, sse, True)]:
        print(f"Rust {name}")
        verify(rlib, arithmetic)
        verify(exe, rows, linked=True, sse=wide)

    # A genuine compiler change has to fail against the other build's
    # intervals. No fallback to the first layout that happens to match.
    verify(SSE, scalar, "encode 495 missing text symbol", linked=True)
    verify(CLIENT, sse, "sse 623 missing text symbol", linked=True, sse=True)
    controls(sse)


if __name__ == "__main__":
    main()
