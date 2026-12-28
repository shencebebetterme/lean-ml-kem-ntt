#!/usr/bin/env python3
"""Collect contiguous x86 instruction bytes and their PC-relative data from Rust's rlib."""

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import tempfile
from dataclasses import dataclass
from pathlib import Path

from prepare import BUILD, KEM, LATTICE, ROOT

MANIFEST = ROOT / "object" / "Cargo.toml"
OUTPUT = ROOT / "MlKem" / "Object" / "Generated.lean"
TARGET = "x86_64-unknown-linux-gnu"
RUSTC = "4a4ef493e3a1488c6e321570238084b38948f6db"
SSE_RUSTC = "59807616e1fa2540724bfbac14d7976d7e4a3860"
SSE_BUILD = BUILD / "object-1.95"
# Legacy Rust symbols include a hash which can vary with the build path.
MONT = "6ml_kem7algebra10montgomery"
NAMES = {
    "forward": MONT + "4avx23ntt",
    "inverse": MONT + "4avx211ntt_inverse",
    "canonical": "14module_lattice10montgomery12canonicalize",
    "prepare": MONT + "11PreparedNtt3new8new_avx2",
    "accumulate": MONT + "10accumulate15accumulate_avx2",
    "addition": "14module_lattice10montgomery3add",
}
LIMITS = {
    "forward": (0x23, 0x92F, "ff1500000000", "4c8db424"),
    "inverse": (0x25, 0xB06, "ff1500000000", "4c8db424"),
    "canonical": (0xA, 0x7D8, "4889f8", "4881c4a8020000"),
    "prepare": (0x1B, 0xF1, "ff1500000000", "5b"),
    "accumulate": (0x7, 0x2E2, "4881ec08060000", "488db42400040000"),
    "addition": (0xB, 0x3E8, "4889fb", "4889e6"),
}
PRODUCT = ROOT / "MlKem" / "Object" / "ProductData.lean"
ADDITION = ROOT / "MlKem" / "Object" / "AdditionData.lean"


def require(test, message):
    if not test:
        raise ValueError(message)


def command(*args, **kwargs):
    return subprocess.check_output(args, cwd=ROOT, env={**os.environ, "LC_ALL": "C"}, **kwargs)


def archive(*, sse=False):
    """A separate lockfile with registry dependencies. No probe or path patch."""
    toolchain = ("+1.95.0",) if sse else ()
    commit = SSE_RUSTC if sse else RUSTC
    target_dir = SSE_BUILD if sse else BUILD / "object"
    rustc = command("rustc", *toolchain, "-vV").decode()
    require(f"commit-hash: {commit}\n" in rustc, "wrong Rust toolchain for object replay")
    lock = MANIFEST.with_name("Cargo.lock").read_text().split("[[package]]")
    for name, version, sha in (KEM, LATTICE):
        records = [p for p in lock if f'name = "{name}"\n' in p]
        require(len(records) == 1 and f'version = "{version}"\n' in records[0] and
                f'checksum = "{sha}"\n' in records[0], f"wrong registry pin for {name}")
    messages = command("cargo", *toolchain, "build", "--release", "--locked", "--manifest-path", MANIFEST,
                       "--target", TARGET, "--target-dir", target_dir,
                       "--message-format", "json-render-diagnostics")
    paths = [Path(p) for m in map(json.loads, messages.splitlines())
             if m["reason"] == "compiler-artifact" and m["target"]["name"] == "ml_kem"
             for p in m["filenames"] if p.endswith(".rlib")]
    require(len(paths) == 1, "expected one ml_kem rlib")
    return paths[0]


def member(rlib):
    members = [s for s in command("ar", "t", rlib).decode().splitlines() if s.endswith(".o")]
    require(len(members) == 1, "expected one code generation unit")
    return command("ar", "p", rlib, members[0])


class ObjectFile:
    """ELF64 little-endian relocatable x86-64 objects produced by the pinned compiler."""

    def __init__(self, data):
        require(len(data) >= 64 and data[:6] == b"\x7fELF\x02\x01" and struct.unpack_from("<HH", data, 16) == (1, 62),
                "expected an ELF64 x86-64 relocatable")
        start, = struct.unpack_from("<Q", data, 40)
        size, count, names = struct.unpack_from("<HHH", data, 58)
        require(size == 64 and 0 < names < count and start + size*count <= len(data),
                "unsupported section layout")
        self.headers = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * size)
                        for i in range(count)]
        require(all(h[1] == 8 or h[4] + h[5] <= len(data) for h in self.headers),
                "truncated ELF section")
        require(self.headers[names][1] == 3, "expected a section name string table")
        self.parts = [data[h[4]:h[4] + h[5]] for h in self.headers]
        strings = self.parts[names]
        self.names = [strings[h[0]:].split(b"\0", 1)[0].decode() for h in self.headers]

    def section(self, function):
        prefix = ".text._ZN" + NAMES[function]
        indices = [i for i, name in enumerate(self.names)
                   if re.fullmatch(re.escape(prefix) + r"17h[0-9a-f]{16}E", name)]
        require(len(indices) == 1, f"missing or ambiguous Rust symbol for {function}")
        h = self.headers[indices[0]]
        # PROGBITS, allocated, executable, not writable or compressed.
        require(h[1] == 1 and h[2] & 0x807 == 6, "unexpected text flags or type")
        return indices[0]

    def relocations(self, index):
        # In ELF64 Rela, r_info holds the symbol index and the relocation type.
        blocks = [i for i, h in enumerate(self.headers) if h[1] == 4 and h[7] == index]
        require(len(blocks) == 1, "expected one relocation section")
        block = blocks[0]
        link = self.headers[block][6]
        require(self.headers[block][9] == 24 and len(self.parts[block]) % 24 == 0 and
                link < len(self.headers) and self.headers[link][1] == 2 and
                self.headers[link][9] == 24, "unexpected RELA or symbol table layout")
        symtab = self.parts[link]
        result = {}
        for offset, info, addend in struct.iter_unpack("<QQq", self.parts[block]):
            require(offset < len(self.parts[index]) and 24 * ((info >> 32) + 1) <= len(symtab),
                    "out-of-range relocation or symbol")
            _, _, _, part, start, _ = struct.unpack_from("<IBBHQQ", symtab, 24 * (info >> 32))
            require(offset not in result, "multiple relocations at one position")
            # PC32 uses the address of the displacement. RIP advances four more bytes.
            result[offset] = (info & 0xFFFFFFFF, part, start + addend + 4)
        return result

    def words(self, relocation, count):
        ty, section, start = relocation
        require(ty == 2 and 0 < section < len(self.headers) and
                self.names[section].startswith(".rodata"), "expected PC32 read-only data")
        h = self.headers[section]
        require(h[1] == 1 and h[2] & 0x807 == 2, "unexpected constant flags or type")
        require(count > 0 and 0 <= start and start + 2*count <= h[5],
                "constant extends past section")
        return struct.unpack_from(f"<{count}H", self.parts[section], start)


@dataclass(frozen=True)
class Row:
    pc: int
    code: bytes
    operands: str
    data: tuple = ()

    def lean(self):
        code = ", ".join(f"0x{c:02x}" for c in self.code)
        data = ", ".join(map(str, self.data))
        return f"  ⟨[{code}], [{data}]⟩"


def read_rows(obj, path, name):
    """Use GNU objdump to delimit instructions. Check coverage against the raw section."""
    section = obj.section(name)
    code = obj.parts[section]
    reloc = obj.relocations(section)
    result = command("objdump", "-dw", "-Mintel", "-j", obj.names[section], path)
    cursor, rows = 0, []
    for line in result.decode().splitlines():
        match = re.fullmatch(r"\s*([0-9a-f]+):\t([0-9a-f ]+)\t(.*)", line)
        if not match:
            continue
        pc, blob = int(match[1], 16), bytes.fromhex(match[2])
        require(pc == cursor and blob and code[pc:pc+len(blob)] == blob,
                f"gap or altered bytes at {name}+0x{cursor:x}")
        cursor += len(blob)
        rows.append(Row(pc, blob, match[3].split("#")[0].strip()))
    require(cursor == len(code), "partial text section")
    # Use a fixed boundary to make a change to either surrounding call site visible.
    lo, hi, prior, after = LIMITS[name]
    require([r.code for r in rows if r.pc + len(r.code) == lo] == [bytes.fromhex(prior)]
            and any(r.pc == hi and r.code.startswith(bytes.fromhex(after)) for r in rows),
            f"{name} core boundaries changed")
    taken = []
    relevant = {k: v for k, v in reloc.items() if lo <= k < hi}
    for r in rows:
        if not lo <= r.pc < hi:
            continue
        entry = relevant.pop(r.pc + len(r.code) - 4, None) if len(r.code) >= 4 else None
        data = ()
        if entry is not None:
            require(r.code[-4:] == bytes(4), "expected a zero PC32 displacement")
            if name in ("canonical", "addition"):
                count = 8
            elif name == "prepare":
                count = 128 if r.code[0] == 0x48 else 16 if r.code[0] == 0xc5 else 1
            elif name == "accumulate":
                count = 2
            else:
                count = 256 if r.code[0] == 0x48 else 1 if r.code[:2] in (b"\xc4\xe2", b"\xc4\x62") else 16
            data = obj.words(entry, count)
        taken.append(Row(r.pc, r.code, r.operands, data))
    require(not relevant and b"".join(r.code for r in taken) == code[lo:hi], "incomplete core")
    return taken


def parts(rows):
    """Split the single counted loop. Lean checks the setup, stride, limit and jump."""
    start, = [i for i, r in enumerate(rows) if r.code == b"\x31\xc0"]
    end, = [i for i, r in enumerate(rows) if r.code[:2] == b"\x0f\x85"]
    dest = rows[end].pc + 6 + int.from_bytes(rows[end].code[2:], "little", signed=True)
    body, = [i for i, r in enumerate(rows) if r.pc == dest]
    require(start < body < end - 2, "bad loop geometry")
    return (rows[:start], rows[start:body], rows[body:end-2], rows[end-2:end+1], rows[end+1:])


def collect(rlib=None):
    data = member(archive() if rlib is None else rlib)
    obj = ObjectFile(data)
    with tempfile.TemporaryDirectory(dir=BUILD) as directory:
        path = Path(directory) / "kernels.o"
        path.write_bytes(data)
        return {name: read_rows(obj, path, name) for name in NAMES}


def generate(functions):
    out = """import MlKem.Object.Decode

/-!
Generated by scripts/object_code.py from an uninstrumented registry build.
Each row contains instruction bytes in memory order and the little-endian
16-bit words referenced by any PC32 relocation. See docs/object.md.
-/
namespace MlKem.Object.Image
"""
    for name, rows in functions.items():
        raw = b"".join(r.code for r in rows)
        sha = hashlib.sha256(raw).hexdigest()
        print(f"{name}  {len(raw)} bytes  {len(rows)} instructions  sha256 {sha}")
        out += f"\n-- .text + 0x{rows[0].pc:x}, {len(raw)} bytes, SHA-256 {sha}\n"
        if name not in ("forward", "inverse"):
            out += f"def {name} : List Raw := [\n" + ",\n".join(r.lean() for r in rows) + "]\n"
            continue
        groups = parts(rows)
        for suffix, group in zip(["Init", "Setup", "Body", "Latch", "Exit"], groups, strict=True):
            out += f"def {name}{suffix} : List Raw := ["
            if group:
                out += "\n" + ",\n".join(r.lean() for r in group)
            out += "]\n\n"
        out += f"def {name} : Image :=\n  ⟨{name}Init, {name}Setup, {name}Body, {name}Latch, {name}Exit⟩\n"
    return out + "\nend MlKem.Object.Image\n"


def sync(rows, *, check):
    for path, names in ((OUTPUT, ("forward", "inverse")),
                        (PRODUCT, ("canonical", "prepare", "accumulate")),
                        (ADDITION, ("addition",))):
        text = generate({name: rows[name] for name in names})
        if check:
            if path.read_text() != text:
                raise SystemExit(f"object bytes or data changed, review {path.relative_to(ROOT)}")
        elif not path.exists() or path.read_text() != text:
            path.write_text(text)
    if check:
        print("All six instruction streams and their data match the locked registry build.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    sync(collect(), check=args.check)
