# One specification, two Rust compilers

Changing only the toolchain left the selected archive instructions intact.
It changed every linked packing loop in the public key client. A check
using the old function layout stopped at `encode 495 missing text symbol`.
The new rank-2 function is 623 bytes long. Inside it, the compiler packs
twice as many coefficients per iteration.

**The main result** is [SsePack.serialize_eq](../MlKem/Object/Migration.lean).
For any byte image `m`, both models of the linked packing intervals return
the same result. No hypothesis restricts the 16-bit inputs to canonical
field elements.

```lean
theorem serialize_eq (m : Region) (hk : 2 ≤ k) (h : k ≤ 4) :
    serialize k m = Encoder.serialize k m
```

[The public key theorem](../MlKem/Object/Migration.lean) then follows by
rewriting the client once and applying the [existing theorem](../MlKem/Object/Client.lean).
Its conclusion still uses the [same coefficient specification](../MlKem/PublicKey.lean).

## What changed in the build?

The experiment uses one [Cargo manifest](../object/Cargo.toml), the
[same lockfile](../object/Cargo.lock), release optimization, one codegen
unit and `x86_64-unknown-linux-gnu`. The [build script](../scripts/object_code.py)
checks the compiler commit and registry pins. Each compiler writes into a
different target directory.

| Measured in the two builds | Rust 1.94.0 | Rust 1.95.0 |
|---|---:|---:|
| rustc commit | [4a4ef49](https://github.com/rust-lang/rust/commit/4a4ef493e3a1488c6e321570238084b38948f6db) | [5980761](https://github.com/rust-lang/rust/commit/59807616e1fa2540724bfbac14d7976d7e4a3860) |
| Checked [archive](object.md) bytes / instructions | 9,223 / 1,576 | 9,223 / 1,576 |
| Packing iterations per row | 64 | 32 |
| Bytes read / written per iteration | 8 / 6 | 16 / 12 |
| Nine packing loops and selected setup, bytes / instructions | 815 / 197 | 1,341 / 285 |
| Checked executable bytes / instructions | 7,255 / 1,257 | 7,781 / 1,345 |
| Linked data references / 16-bit words | 47 / 1,337 | 56 / 1,409 |
| Matched [ACVP cases](public-key.md#what-is-tested) / public bytes | 75 / 88,800 | 75 / 88,800 |

The compiler change added nine references to 16-byte masks. The linked
totals include the same five arithmetic intervals, forward and sign
wrappers, and three suffix copies. Both readers check the arithmetic
archive rows. The Rust reader also checks the wrapper and linked rows,
15 linked conditional branches and three linked calls. Scope overlaps
between builds and between files. Instruction counts measure static
coverage. This experiment makes no speed claim.

## How can a 32-step loop match a 64-step loop?

Take one group of eight words starting at byte `s`. The vector loop uses
one unaligned 16-byte load. It groups adjacent words into four dwords.

```text
input bytes      s .. s+3      s+4 .. s+7      s+8 .. s+11      s+12 .. s+15
dword lane           0              1                2                 3
output bytes       0..2           3..5             6..8              9..11
scalar step              first                            second
```

1. [The lane theorem](../MlKem/Object/SsePack.lean) starts with
   `d = (y << 16) | x`. The vector operations mask the low half and shift
   the high half down by 16 and back up by 12. Their OR agrees with the
   low 32 bits of the independent [128-bit reference](../MlKem/Encode12.lean).
   Each dword gives a 16-bit store and an 8-bit store.
2. `MOVD` extracts the low dword. For the other three values, the
   [instruction model](../MlKem/Object/SseCode.lean) uses `PSHUFD` with
   selectors `0x55`, `0xee` and `0xff`. Only the low two bits select the
   dword consumed by each subsequent `MOVD`. `chunk_eq` equates the four
   stores of three bytes to two scalar chunks. The scalar pointer starts
   at `s + 6` and uses negative offsets.
3. `loop_eq` couples the two loops for any byte image, source address,
   iteration budget `n` and output index `12r`. The scalar budget is `2n`.
   Its first comparison sees `12r + 6`, which cannot equal 384. Its second
   sees `12r + 12`, the same value tested by the vector iteration. The
   theorem also matches failure on exhausted fuel.
4. `execute_eq` instantiates the proof for each of the nine decoded rows.
   The unchanged suffix and row assembly complete `serialize_eq`. The
   separate [call and iterator contracts](calls.md) still apply to the
   post-sampling client.

## Which bytes were checked?

The [ELF reader](../audit/src/linked.rs) decodes each function from the
start. Rust 1.95.0 hoists the pointer setup and output counter reset. In
later rows it loads the mask into XMM2 before the loop. The table lists
the start of each selected piece relative to its symbol, in hexadecimal.

| Rank | Symbol size | Pointer setup | Counter zeroing | Mask preload | Loop head | Suffix |
|---|---:|---|---|---|---|---|
| 2 | `26f` | `18 ca` | `24 12e` | `– 141` | `40 150` | `23f` |
| 3 | `34f` | `2c b0 1b6` | `1d 114 213` | `– 127 226` | `30 130 230` | `31f` |
| 4 | `46f` | `18 ca 1d6 2d6` | `24 12e 233 333` | `– 141 246 346` | `40 150 250 350` | `43f` |

In each first row the mask is a RIP-relative operand of `PAND`.
The rank-3 first loop has a 128-byte backwards jump encoded with a
signed one-byte displacement. The other first loops span 138 bytes.
Later loops span 134 bytes. The reader checks the alignment, permissions
and 16 bytes behind every mask reference.

The setup pieces are separate from the loops. The model assumes the
intervening code preserves the indicated values and supplies accessible,
disjoint input and output regions. It models statements about register
roles and vector lanes using [Intel's instruction reference, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html).
It does not verify the compiler, full ISA, runtime dispatch or loader.
The [public key proof boundary](public-key.md#limits) remains unchanged.

## Replay the migration

```sh
rustup toolchain install 1.95.0 --profile minimal --no-self-update
lake build MlKem.Object.Migration
lake env lean --run tests/Migration.lean
python3 tests/migration.py
python3 scripts/keys.py --both --all
```

* [Thirteen Lean controls](../tests/Migration.lean) include the limiting
  short displacement, both stop conditions and three images with words
  above 4095. Changing `0xee` to `0xaa` changes only unused shuffle fields.
  Changing it to `0xef` changes the selected word. Clearing one mask bit
  changes precisely bytes `12j` for the ramp fixture.
* [The ELF test](../tests/migration.py) first checks both compilers against
  the same six generated streams. It requires each executable to fail
  against the other layout and rejects seven edits to temporary data copies.
* [The full check](../scripts/check.sh) runs both unmodified Rust clients
  on the same public seeds. Lean runs both executable models on independent
  sampled arrays. CI checks both executable digests again after the run.
