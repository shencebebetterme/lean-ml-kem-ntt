# Source correspondence

The Lean statements concern executable bit-vector definitions. Some definitions
come directly from small Rust bodies. The two register programs are
generated from calls in the AVX2 wrappers. Handwritten models supply the
meaning of those calls and the geometry of the array loops.

The separate [object proof](object.md) starts from uninstrumented Rust
object sections and joins the source model at the transform and accumulator
outputs. It also covers the compiled sign correction and preparation.
Its binary coverage and trust assumptions differ from the quotations below.

## Reproduce the quotations

`scripts/extract.py` reads the original crates.io archives, checks their SHA-256
hashes and copies selected source bodies into
[Generated.lean](../MlKem/Source/Generated.lean). The runtime probe reads
separate unpacked copies. The extractor never reads its instrumented output.

```sh
python3 scripts/extract.py --check
lake build MlKem.Source.Refinement +CryptoAutomation.Negative
python3 tests/source.py --proof-tests
```

Run `python3 scripts/extract.py` without the flag to regenerate the checked-in
file. Review the resulting diff. A changed header, missing body, ambiguous
selector, unsupported syntax or changed count of stage calls fails the build.
There is no general Rust frontend here. Selection relies on the layout of the
two pinned archives.

[The source controls](../tests/source.py) modify isolated strings after the
archive check. Five structural edits must stop extraction. Five other edits
must reach Lean and fail at the intended theorem. The test elaborates the
unmodified baseline first. Each modified input is compiled through the
target theorem with the shared [`#crypto_reject` command](../vendor/lean-crypto-automation/CryptoAutomation/Negative.lean).
The command discards that declaration after inspecting its diagnostics.
The two program checks must leave unsolved routing goals. The scalar checks
must exhibit a definitional mismatch, and the table check must have the
expected tag and row. A timeout, unrelated error or unexpected success
fails the test.

| Rust edit preserved by extraction | Expected proof failure |
|---|---|
| Use addition for both forward outputs | `forwardPair_eq` |
| Read the other left coefficient in the prepared term | `step_eq` |
| Select half `0x21` in place of `0x20` | `origins` reports row 0 |
| Exchange two final shuffles | `forwardProgram_eq` |
| Start the inverse length-2 table at 126 | `inverseProgram_eq` |

| Crate | Release | Git revision | Archive SHA-256 |
|---|---|---|---|
| [module-lattice](https://crates.io/crates/module-lattice/0.2.7) | 0.2.7 | [9228103](https://github.com/RustCrypto/KEMs/tree/9228103eee4d806bcf8b1acc209a1442b61006a6/module-lattice) | `c396ab437b035a3a853cb605424c527a62400ce0388cdd6391c2167b3e1e54b4` |
| [ml-kem](https://crates.io/crates/ml-kem/0.3.8) | 0.3.8 | [9bcd024](https://github.com/RustCrypto/KEMs/tree/9bcd024f0d18641e967ce1e05e86acad31b4ddaf/ml-kem) | `9925a4d0a6f32ee14147ecbc92a268e7caf4d763225c7c71241d2bae0ac61d4c` |

Upstream snippets are copyright RustCrypto Developers and included under the
[upstream MIT terms](../third_party/RustCrypto-MIT.txt). The revision
identifiers come from each release's `.cargo_vcs_info.json`.

## What gets copied

| Rust source | Quotations and specializations | Verification |
|---|---|---|
| [i16 lane implementation](https://github.com/RustCrypto/KEMs/blob/9228103eee4d806bcf8b1acc209a1442b61006a6/module-lattice/src/montgomery.rs#L100-L198) | Select the ordinary multiply branch. Substitute the i16 `impl_lane!` arguments, `BITS = 16` and the two multiplier names. Keep the local high-half closure and wrapping operations. | `Source.wide_eq`, `Source.fqmul_eq`, [Montgomery](../MlKem/Machine/Montgomery.lean) |
| [Barrett](https://github.com/RustCrypto/KEMs/blob/9bcd024f0d18641e967ce1e05e86acad31b4ddaf/ml-kem/src/algebra/montgomery.rs#L108-L121) | Remove one lint attribute, retain the constant expression, casts, signed shifts, shadowing and wrapping subtraction. | `Source.narrow_mul` and `Source.barrett_eq` for every input word |
| [Canonicalization](https://github.com/RustCrypto/KEMs/blob/9228103eee4d806bcf8b1acc209a1442b61006a6/module-lattice/src/montgomery.rs#L437-L449) | Project one array coordinate, instantiate its sign mask, preserve the output bit pattern. | `Source.canonical_eq` and `Machine.canonicalize_exact` |
| [Algorithms 9 and 10](https://github.com/RustCrypto/KEMs/blob/9228103eee4d806bcf8b1acc209a1442b61006a6/module-lattice/src/montgomery.rs#L477-L601) | Copy the inner mutable pair updates, append a read of both locations and collect top-level length and iteration arguments for N = 128. | `Source.forwardOp_eq`, `Source.inverseOp_eq`, `Source.forward_eq`, `Source.inverse_eq` |
| [Algorithms 11 and 12](https://github.com/RustCrypto/KEMs/blob/9bcd024f0d18641e967ce1e05e86acad31b4ddaf/ml-kem/src/algebra/montgomery.rs#L206-L291) | Project fixed-coordinate prepare, multiply-add and finish expressions. Pass table entries as arguments, expand compound assignments and specialize the field wrappers. The i32 wrapping product preserves all bits through the signed/unsigned reinterpretations. | `Source.unsigned_left` handles zero extension of the canonical left input. `Source.accumulate_correct` covers every list with at most four terms. |
| [AVX2 arithmetic](https://github.com/RustCrypto/KEMs/blob/9bcd024f0d18641e967ce1e05e86acad31b4ddaf/ml-kem/src/algebra/montgomery/avx2.rs#L129-L167) | Copy `multiply`, `reduce` and both butterfly bodies. Interpret intrinsics lane by lane, including signed high multiplication and immediate shift. | `Source.Simd.forward_eq` and `Source.Simd.inverse_eq` |
| [AVX2 shuffles](https://github.com/RustCrypto/KEMs/blob/9bcd024f0d18641e967ce1e05e86acad31b4ddaf/ml-kem/src/algebra/montgomery/avx2.rs#L170-L198) | Copy all four bodies with their immediate selectors, nested unpack operations and lexical shadowing. | [Register semantics](../MlKem/Source/Registers.lean) and [Simd.origins](../MlKem/Source/Network.lean) |
| [AVX2 wrappers](https://github.com/RustCrypto/KEMs/blob/9bcd024f0d18641e967ce1e05e86acad31b4ddaf/ml-kem/src/algebra/montgomery/avx2.rs#L203-L307) | Translate layer widths, initial counters, the six lane-table arguments, all short calls and the inverse midpoint. Check the other wrapper statements against their expected shapes. | `Simd.forwardProgram_eq` and `Simd.inverseProgram_eq` relate the output and all seven pre-shuffle snapshots in each direction. |

[Syntax.lean](../MlKem/Source/Syntax.lean) defines the quotation grammar.
Addition, subtraction and multiplication use fixed-width release semantics.
Casting down keeps the low bits. Signed widening replicates the sign.
`>>` on signed words is an arithmetic shift. The constants used for shifts
are within their lane widths. Two previously split, disjoint locations are
represented by lexical bindings. A write rebinds one location for subsequent
expressions. [Smoke.lean](../tests/Smoke.lean) checks sequential reads after writes.

## A concrete shuffle check

Take `swap_halves`. The copied
[128-bit permutation](https://doc.rust-lang.org/core/arch/x86_64/fn._mm256_permute2x128_si256.html)
uses `0x20` and `0x31`. The [Lean interpreter](../MlKem/Source/Registers.lean)
starts with two registers of sixteen distinct input labels. An optional
label distinguishes a zero fill from a read of position 0. The
[32-bit shuffle](https://doc.rust-lang.org/core/arch/x86_64/fn._mm256_shuffle_epi32.html)
selects pairs of labels independently in each half. The
[low](https://doc.rust-lang.org/core/arch/x86_64/fn._mm256_unpacklo_epi32.html) and
[high](https://doc.rust-lang.org/core/arch/x86_64/fn._mm256_unpackhi_epi64.html)
unpack operations interleave groups of two or four labels.

`origins` checks all four resulting maps at every position against
[separate formulas](../MlKem/AVX2/Shuffle.lean). The resulting equalities
apply to arbitrary input words. [The hardware probe](../interop/probe/shuffle.rs)
runs each original function on the nonzero labels 1 through 256. This
is an independent runtime check of 1,024 outputs when AVX2 is available.

## What gets modeled separately

* [Layout](../MlKem/Layout.lean) and [InPlace](../MlKem/InPlace.lean) supply
  the index formulas and sequential loop. The proof shows that each processed
  pair has its final values and each waiting pair still has its input. It also
  supplies the index bounds needed by the total Lean reads and writes.
* [Roots](../MlKem/Roots.lean) and [Tables](../MlKem/Machine/Tables.lean)
  supply the power tables and identify their factors. Table positions use
  closed formulas for the increasing and decreasing counters.
* [Shuffle](../MlKem/AVX2/Shuffle.lean), [Routing](../MlKem/AVX2/Routing.lean)
  and [Network](../MlKem/AVX2/Network.lean) specify data movement by explicit
  lane maps. The generated programs refine these maps. The interpreter
  lifts each invocation to the eight disjoint register pairs and uses
  `8 / width` counter updates for each whole-register stage. [Trace](../MlKem/AVX2/Trace.lean) exposes packed values before
  restoring coefficient order. [Correspondence](../MlKem/AVX2/Correspondence.lean)
  proves the captured layouts are bijections and relates every individual
  snapshot to the field transform prefix.
* [Refinement](../MlKem/Source/Refinement.lean) supplies the surrounding
  control flow, including input representation, table arguments, list folds,
  final reduction and scale.

The trusted correspondence includes the extractor, the quotation semantics,
handwritten structural models and the binding of Rust names to Lean definitions.
Lean checks the expanded terms. This source path excludes general Rust semantics,
borrow checking, allocation, raw loads, ABI, runtime dispatch, generated
instructions, NEON and the RV32I software multiply path. No assertion about
timing, side channels or the security of the full KEM follows from these
functional statements.

## Runtime cross-check

[scripts/prepare.py](../scripts/prepare.py) verifies each digest, unpacks into
`.build/` and appends a private-API bridge and traced copies. Each call checks
the original generic transform, its traced copy and the original dispatch
entry point for equality. On compatible x86 machines, the same runtime feature
check gates a fourth call to an instrumented AVX2 copy. Both 16-lane registers
are captured **before** each short layer's output is rearranged. The original
implementation remains untouched inside the crate. No instrumented crate is
published or installed.

[Compare.lean](../Compare.lean) requires a feature header and an independently
constructed set of unique record labels. It verifies lane counts and values
for each stage, all tables in the stream, and final outputs from both the
handwritten models and the quotations. The forward reference evaluates the
two parity subsequences directly. The convolution reference wraps the
schoolbook product with a minus sign.

Each `macK` record in the `ntt-v3` stream uses its inputs twice. The
[bridge](../interop/probe/bridge.rs) first treats them as NTT coordinates
and checks the wide sum directly. It then invokes RustCrypto's vector NTT
on both coefficient vectors, prepares the right operand, accumulates the
products and invokes one inverse. The checker compares this second output
against the two [quoted pipelines and the independent sum of convolutions](../MlKem/Dot.lean).
The bridge exercises K from 1 through 4. The empty list is covered by Lean
and its smoke tests.

[negative.py](../tests/negative.py) corrupts fields, duplicates or drops records and checks where rejection occurs.
An AVX2 host also exercises a portable-only stream with SIMD fields removed.

The Lean checker and [viewer export](trace/) both use the same
[quoted tracing functions](../MlKem/Source/Trace.lean) as the per-layer
proofs. The mapping to a visible grid, trace serialization and Rust probe
are outside Lean's proof. The Node tests independently recompute the two
field outputs at each selected butterfly in the saved dataset.

The samples are deterministic public inputs. They provide executable evidence
for the correspondence. The universal quantification comes from the Lean
proofs.
