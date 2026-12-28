#!/usr/bin/env python3
"""Audit the exact public test client. Edited copies are data only and never run."""

import struct
import subprocess
import tempfile
from pathlib import Path

from elf import collector, patch, prepare, verify

CLIENT = collector.BUILD / "object" / collector.TARGET / "release" / "public"


def symbol(prefix, size=None, client=CLIENT):
    symbols = subprocess.check_output(["nm", "-S", client], text=True)
    entries = [line.split() for line in symbols.splitlines() if len(line.split()) == 4]
    address, = [int(a, 16) for a, s, _, name in entries
                if name.startswith("_ZN" + prefix + "17h") and (size is None or int(s, 16) == size)]
    return address


def locate(data, address):
    table, = struct.unpack_from("<Q", data, 32)
    width, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        at = table + i*width
        kind, flags, start, virt, _, size = struct.unpack_from("<IIQQQQ", data, at)
        if kind == 1 and virt <= address < virt+size:
            return start+(address-virt), at+4, flags
    raise ValueError("unmapped address")


def main():
    _, rows = prepare(linked=True)
    verify(CLIENT, rows, linked=True)
    raw = CLIENT.read_bytes()
    base = symbol(collector.NAMES["forward"])
    offset, _, _ = locate(raw, base)
    # The first two broadcasts use distinct constants. Redirect the first
    # to the second while keeping the opcode, address range and access size.
    disp, = struct.unpack_from("<i", raw, offset+0x31)
    second, = struct.unpack_from("<i", raw, offset+0x3e)
    word, flag_pos, flags = locate(raw, base+0x35+disp)
    first = "forward +0x2c "
    prefix = "6ml_kem3pke22EncryptionKey$LT$P$GT$8to_bytes"
    k2, k3, k4 = [locate(raw, symbol(prefix, size))[0] for size in (495, 671, 879)]
    with tempfile.TemporaryDirectory() as directory:
        copy = Path(directory) / "fixture.elf"

        def reject(data, message):
            copy.write_bytes(data)
            verify(copy, rows, message, linked=True)

        reject(patch(raw, offset+0x31, "<i", second+0x42-0x35), first+"referenced words differ")
        reject(patch(raw, word, "B", raw[word] ^ 1), first+"referenced words differ")
        reject(patch(raw, flag_pos, "<I", flags | 2), first+"unexpected segment permissions")
        # Reuse a different valid call slot, then change only a copy length.
        sign_disp, = struct.unpack_from("<i", raw, offset+0x953)
        reject(patch(raw, offset+0x1F, "<i", sign_disp+0x957-0x23),
               "forward.entry +0x1d call target differs")
        reject(patch(raw, offset+0x93B, "<I", 511),
               "forward.exit +0x93a instruction bytes or boundary differ")
        # Row base, shift count, rho displacement, final loop back edge.
        for place, label in [(k2+0x30, "encode 495 +0x2c"), (k2+0x4c, "encode 495 +0x4a"),
                             (k3+0x274, "rho 671 +0x26f"), (k4+0x2d9, "encode 879 +0x2d8")]:
            reject(patch(raw, place, "B", raw[place] ^ 2),
                   label+" instruction bytes or boundary differ")


if __name__ == "__main__":
    main()
