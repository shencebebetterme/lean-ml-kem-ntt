#!/usr/bin/env python3
"""Check actual Lean rows against a second reader and exercise the extraction boundary."""

import struct
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import object_code as collector

MANIFEST = ROOT / "audit" / "Cargo.toml"
CHECKER = MANIFEST.parent / "target" / "debug" / "ntt-object-audit"


def verify(path, rows, failure=None, *, linked=False, sse=False):
    argv = [CHECKER, "--linked-sse" if sse else "--linked", path] if linked else [CHECKER, path]
    result = subprocess.run(argv, text=True, capture_output=True, input=rows, timeout=30)
    if failure is None:
        if result.returncode:
            raise RuntimeError(f"Rust ELF check failed: {result.stderr}")
        print(result.stdout.strip())
    elif result.returncode != 1 or failure not in result.stderr:
        raise RuntimeError(f"expected {failure!r}, got {result.returncode}: {result.stderr}")
    else:
        print(f"Rejected at {failure}")


def patch(raw, offset, fmt, value):
    changed = bytearray(raw)
    struct.pack_into(fmt, changed, offset, value)
    return bytes(changed)


def rela(obj, name, pc):
    section = obj.section(name)
    block, = [i for i, h in enumerate(obj.headers) if h[1] == 4 and h[7] == section]
    entries = struct.iter_unpack("<QQq", obj.parts[block])
    entry, = [i for i, (offset, _, _) in enumerate(entries) if offset == pc]
    return obj.headers[block][4] + entry*24


def prepare(linked=False):
    rlib = collector.archive()
    subprocess.run(["cargo", "build", "--locked", "--manifest-path", MANIFEST,
                    "--target-dir", CHECKER.parents[1]], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "MlKem.Object.Generated", "MlKem.Object.ProductData",
                    "MlKem.Object.AdditionData", "MlKem.Object.EncoderCode", "MlKem.Object.FrameCode",
                    "MlKem.Object.SseCode"],
                   check=True, cwd=ROOT)
    return rlib, export("--linked") if linked else export()


def export(*args):
    return subprocess.check_output(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tests/Rows.lean", *args],
        cwd=ROOT, text=True)


def main():
    rlib, rows = prepare()
    verify(rlib, rows)

    # Keep the concatenated text identical while moving an instruction boundary.
    lines = rows.splitlines(keepends=True)
    left, right = [line.split("\t") for line in lines[:2]]
    first, right[1] = right[1].split(",", 1)
    left[1] += "," + first
    changed = "\t".join(left) + "\t".join(right) + "".join(lines[2:])
    verify(rlib, changed, "forward +0x23 instruction bytes or boundary differ")
    verify(rlib, rows.replace("\t1628,1628,", "\t1629,1628,", 1),
           "inverse +0x27 referenced words differ")
    verify(rlib, rows.replace("\t31498\n", "\t\n", 1), "forward +0x2c referenced words differ")
    verify(rlib, "".join(lines[:-1]), "missing Lean row")
    verify(rlib, rows + lines[-1], "trailing Lean row")

    # Only temporary data copies are edited. Neither reader executes the objects.
    original = rlib.read_bytes()
    raw = collector.member(rlib)
    if original.count(raw) != 1:
        raise ValueError("missing unique archive member")
    obj = collector.ObjectFile(raw)
    ref = rela(obj, "inverse", 0x2A)
    _, table, _ = obj.relocations(obj.section("inverse"))[0x2A]
    headers, = struct.unpack_from("<Q", raw, 40)
    flags = headers + table*64 + 8
    edited = [
        (patch(raw, flags, "<Q", obj.headers[table][2] | 1),
         "unexpected constant flags or type", "unexpected ELF section permissions"),
        (patch(raw, ref + 8, "<I", 1),
         "expected PC32 read-only data", "expected an explicit PC32 reference"),
        (patch(raw, ref + 16, "<q", 0),
         "constant extends past section", "constant extends past section"),
    ]
    with tempfile.TemporaryDirectory() as directory:
        copy = Path(directory) / "fixture.rlib"

        def reject(payload, diagnostic):
            copy.write_bytes(original.replace(raw, payload))
            verify(copy, rows, diagnostic)

        for payload, python_error, rust_error in edited:
            bad = collector.ObjectFile(payload)
            try:
                bad.words(bad.relocations(bad.section("inverse"))[0x2A], 256)
            except ValueError as error:
                if str(error) != python_error:
                    raise
            else:
                raise RuntimeError(f"Python accepted a bad constant, expected {python_error}")
            reject(payload, "inverse +0x27 " + rust_error)
        # Redirect a broadcast to the next legal halfword. Header, bounds,
        # code bytes, displacement field and permissions are all unchanged.
        pos = rela(obj, "forward", 0x31) + 16
        addend, = struct.unpack_from("<q", raw, pos)
        reject(patch(raw, pos, "<q", addend + 2), "forward +0x2c referenced words differ")
        reject(patch(raw, ref, "<Q", 0x2B), "inverse +0x27 missing PC32 relocation")

        # Same code, different destination. Substitute the well-formed
        # canonicalize binding for the input memcpy and keep the addend.
        info, = struct.unpack_from("<Q", raw, rela(obj, "forward", 0x953) + 8)
        reject(patch(raw, rela(obj, "forward", 0x1F) + 8, "<Q", info),
               "forward.entry +0x1d call target differs")
        reject(patch(raw, rela(obj, "inverse", 0xB20) + 16, "<q", -3),
               "inverse.exit +0xb1e expected GOTPCREL call with addend -4")


if __name__ == "__main__":
    main()
