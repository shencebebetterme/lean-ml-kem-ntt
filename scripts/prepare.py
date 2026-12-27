#!/usr/bin/env python3
"""Create an isolated, append-only probe of hash-pinned crates.io sources."""

import hashlib
import re
import tarfile
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent.parent
BUILD = ROOT / ".build"
PROBE = ROOT / "interop" / "probe"


LATTICE = ("module-lattice", "0.2.7",
           "c396ab437b035a3a853cb605424c527a62400ce0388cdd6391c2167b3e1e54b4")
KEM = ("ml-kem", "0.3.8",
       "9925a4d0a6f32ee14147ecbc92a268e7caf4d763225c7c71241d2bae0ac61d4c")


def checked_archive(name, version, digest):
    BUILD.mkdir(exist_ok=True)
    label = f"{name}-{version}"
    archive = BUILD / f"{label}.crate"
    if archive.exists():
        contents = archive.read_bytes()
    else:
        url = f"https://static.crates.io/crates/{name}/{label}.crate"
        with urlopen(url, timeout=90) as response:
            contents = response.read()
    if hashlib.sha256(contents).hexdigest() != digest:
        raise ValueError(f"unexpected archive hash for {archive}")
    if not archive.exists():
        archive.write_bytes(contents)
    return archive


def unpack(name, version, digest):
    label = f"{name}-{version}"
    archive = checked_archive(name, version, digest)
    with tarfile.open(archive) as tar:
        for entry in tar:
            if not entry.isfile():
                continue
            path = Path(entry.name)
            if path.parts[0] != label or ".." in path.parts:
                raise ValueError(f"invalid crate member {path}")
            if path.parts[1] != "src" and path.name not in {
                "Cargo.toml", "README.md", "LICENSE-MIT", "LICENSE-APACHE", ".cargo_vcs_info.json"
            }:
                continue
            out = BUILD / path
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(tar.extractfile(entry).read())
    return BUILD / label / "src"


def trace_copy(source, function):
    # Duplicate the actual body, retaining the k counter, bounds, panics,
    # reduction and calls to the original private layer functions.
    start = source.index(f"pub fn {function}<")
    end = source.index("\n}", start) + 2
    body = source[start:end]
    body = body.replace(f"pub fn {function}<", f"pub fn trace_{function}<", 1)
    body = body.replace("    input: ", "    trace: &mut [[F::Lane; 256]; 7],\n    input: ", 1)
    pattern = re.compile(
        rf"^    {function}_layer::<F, N, (\d+), (\d+)>\(&mut f, zetas, &mut k\);$", re.M
    )
    pairs = [(int(a), int(b)) for a, b in pattern.findall(body)]
    expected = [(128 >> i, 1 << i) for i in range(7)]
    if function == "ntt_inverse":
        expected.reverse()
    if pairs != expected:
        raise ValueError(f"unexpected schedule for {function}: {pairs}")
    indices = iter(range(7))
    return pattern.sub(lambda m: f"{m[0]}\n    trace[{next(indices)}] = f;", body)


def trace_avx(source, function):
    """Snapshot the packed register pair *before* restoring coefficient order."""
    start = source.index(f"pub(super) fn {function}(")
    body = source[start:source.index("\n}", start) + 2]
    body = '#[target_feature(enable = "avx2")]\n' + body.replace(
        f"fn {function}(", f"fn trace_{function}(", 1
    ).replace("U256>) ->", "U256>, trace: &mut [[i16; 256]; 7]) ->", 1)
    wide = re.compile(rf"^    {function}_layer::<(\d+)>\(&mut v, &mut k\);$", re.M)
    packed = re.compile(
        r"^        let \(a, b\) = (?:inverse_)?butterfly\(a, b, "
        r"lanes\(&NTT_(?:INVERSE_)?LEN_(\d+), i\)\);$", re.M
    )
    inverse = function == "ntt_inverse"
    widths = ["8", "4", "2", "1"]
    if wide.findall(body) != (widths[::-1] if inverse else widths):
        raise ValueError(f"unexpected long AVX2 layers for {function}")
    if packed.findall(body) != (widths[:3][::-1] if inverse else widths[:3]):
        raise ValueError(f"unexpected short AVX2 layers for {function}")
    long_steps = iter(range(3, 7) if inverse else range(4))
    short_steps = iter(range(3) if inverse else range(4, 7))
    body = wide.sub(lambda m: f"{m[0]}\n    trace[{next(long_steps)}] = store(v);", body)

    def capture(match):
        step = next(short_steps)
        return f"""{match[0]}
        let mut snapshot = [a; 16];
        snapshot[1] = b;
        trace[{step}][i * 32..i * 32 + 32].copy_from_slice(&store(snapshot)[..32]);"""

    return packed.sub(capture, body)


def main():
    lattice = unpack(*LATTICE)
    kem = unpack(*KEM)
    src = lattice / "montgomery.rs"
    original = src.read_text()
    with src.open("a") as out:
        for name in ("ntt", "ntt_inverse"):
            out.write("\n#[doc(hidden)]\n" + trace_copy(original, name) + "\n")
        out.write((PROBE / "tables.rs").read_text())
    with (kem / "lib.rs").open("a") as out:
        out.write("\n#[doc(hidden)]\npub mod lean_probe;\n")
    (kem / "lean_probe.rs").write_bytes((PROBE / "bridge.rs").read_bytes())
    with (kem / "algebra.rs").open("a") as out:
        out.write("\npub(crate) fn probe_gamma(i: usize) -> u16 { GAMMA[i].0 }\n")
        out.write("pub(crate) use montgomery::{probe_avx, probe_shuffles};\n")
    simd = kem / "algebra" / "montgomery" / "avx2.rs"
    original = simd.read_text()
    with simd.open("a") as out:
        for name in ("ntt", "ntt_inverse"):
            out.write("\n" + trace_avx(original, name) + "\n")
        out.write("\n" + (PROBE / "shuffle.rs").read_text())
    with (kem / "algebra" / "montgomery.rs").open("a") as out:
        out.write("\n" + (PROBE / "simd.rs").read_text())
    print("Prepared hash-checked ml-kem 0.3.8 and module-lattice 0.2.7")


if __name__ == "__main__":
    main()
