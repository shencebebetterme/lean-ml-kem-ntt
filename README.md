# RustCrypto ML-KEM NTT in Lean 4

[![Verification](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean/actions/workflows/ci.yml)
[中文导读](docs/zh.md) · [Offline explorer](docs/trace/) · [Rust correspondence](docs/source.md) · [Proof guide](docs/proof.md) · [FIPS 203](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf)

**For every pair of 256-coefficient polynomials, the modeled RustCrypto
pipeline computes their schoolbook product modulo $X^{256}+1$ and 3329.**
This includes the forward and inverse transforms, Montgomery arithmetic,
prepared base-case multiplication and the AVX2 shuffle network. Lean checks
separate theorems for the portable and packed paths.

Start with [the end-to-end proofs](MlKem/Source/Refinement.lean) and
[the independent coefficient formula](MlKem/Product.lean).
The following is the portable statement in `MlKem.Source`.

```lean
theorem product_correct (a b : Poly) :
    inverse (multiply (forward (load a)) (forward (load b))) =
      load (schoolbook a b)
```

`Poly` contains 256 arbitrary elements of `Fin 3329`. The left side operates
on 16- and 32-bit words. The right side is a signed convolution with
wraparound. The [AVX2 statement](MlKem/Source/Refinement.lean) substitutes a
separate register layout and a different inverse reduction schedule.

[The inner-product proofs](MlKem/Dot.lean) extend this to **a sum of up to
four products with one final inverse**. Both `Source.dot_correct` and
`Source.Simd.dot_correct` start with coefficients. The reference simply
adds the schoolbook results. The algebraic lemma `ntt_dot` works for
arbitrarily many pairs. The length bound enters at the wide accumulator.

## Why do 1643 and −1686 both pass?

Open `docs/trace/index.html` in a local checkout to [inspect the recorded
trace](docs/trace/). To take the demo to an interview, run
`python3 scripts/bundle.py` and open `.build/ntt-explorer.html` offline.
That single file includes the recorded data, with no build or server required.

The third inverse butterfly layer leaves 61 different signed words in the
two backends for this input. At coefficient 37, AVX2
keeps the sum −1686 while the portable path reduces it to 1643. Both
represent the same field element. Each also matches its own Lean model
bit for bit. Select another cell to see its physical address and inputs.

[The snapshot theorems](MlKem/Source/Trace.lean) lift this observation to
**every stage and every physical lane** of the quoted models. Forward
words agree exactly after reindexing. For canonical inverse inputs, 3329
divides the signed difference at each capture. The proof also bounds each
unreduced word before the next butterfly.

[![Inverse stage 3, coefficient 37, at register 2 lane 5](docs/trace/preview.png)](docs/trace/)

## How close is the proof to Rust?

[Selected Rust bodies](MlKem/Source/Generated.lean) are generated directly from
the hash-pinned `ml-kem 0.3.8` and `module-lattice 0.2.7` archives. A small
[Lean grammar](MlKem/Source/Syntax.lean) interprets their casts, shifts,
assignments, lane arithmetic and shuffle immediates. The [AVX2 extractor](scripts/network.py)
also translates the layer order, widths, table parameters and shuffles.
[Lean checks the resulting programs](MlKem/Source/Network.lean) against
independent layout formulas, including every captured stage. Handwritten
models supply the intrinsic semantics, loop geometry and table construction.
CI regenerates the quotations and checks executable traces from the original crates.

The theorems are about the resulting Lean terms. The [correspondence
map](docs/source.md) lists the manual steps and unverified boundary, including
the extractor, runtime dispatch, memory operations, compiler, NEON and timing.
This repository addresses functional correctness of the transform and product.

## Reproduce

With [elan](https://github.com/leanprover/elan), [rustup](https://rustup.rs/)
and Python 3.10 or newer on Linux, run one of the following commands. Lean
4.35.0 and Rust 1.94.0 are pinned. The Lean build uses the bundled toolchain and a local
snapshot of the automation library.

```sh
scripts/check.sh --lean   # build, regressions, axiom audit, leanchecker and Nanoda
scripts/check.sh          # also regenerate and compare 67 Rust records
scripts/check.sh --all    # run the complete 759-record suite and replay the viewer data
node --test tests/trace.mjs  # optional locally, checks the math and bundle with Node 20+
```

The first command needs no Rust installation or crate downloads. The other
two shell commands use Cargo's locked dependencies and prepare instrumented copies in
`.build/`. Only deterministic public test data is used.

| Full suite | Records | Independent comparison |
|---|---:|---|
| Tables and register positions | 1 | Powers, inverse multiples, gamma, scale and 1,024 shuffle labels on AVX2 |
| Forward and inverse | 588 | Six edge inputs, all 256 basis vectors and 32 samples in each direction |
| MAC and inner product | 136 | 34 families for each K from 1 to 4, checking both the NTT-domain sum and the coefficient result |
| Negacyclic products | 34 | Schoolbook convolution including $X^{255}X=-1$ |

This covers **1,053,696 signed intermediate values per available backend**.
The portable trace is mandatory. AVX2 is captured on CPUs that support it.
The Lean AVX2 model is evaluated on every host. A successful AVX2 run prints

```text
Matched 759 records, 1053696 portable and 1053696 AVX2 signed stage lanes.
```

[Negative controls](tests/negative.py) deliberately alter one coefficient,
drop a record and repeat a label. A mismatch identifies the case, direction,
layer and lane. For example, changing one packed register value reports
`fwd/zero AVX2 len=2 lane 31`. A second [set of controls](tests/source.py)
checks ten edits in memory before any instrumentation. Changing an AVX2
selector from `0x20` to `0x21` must fail the Lean routing proof at lane zero.
The shared command `#crypto_reject table 0` checks the diagnostic tag and row.

## Review in five minutes

1. [Read a quoted inverse butterfly](MlKem/Source/Generated.lean) and
   [follow its refinement](MlKem/Source/Refinement.lean). The original first
   operand must survive the first write.
2. [Inspect the stage invariant](MlKem/InPlace.lean). Already processed
   pairs carry their final values. All later pairs still have their inputs.
3. [Check the AVX2 midpoint](MlKem/AVX2/Transform.lean). One signed reduction
   between short and long stages gives strict bounds of 26,632 and 26,640.
4. [Follow the algebra](docs/proof.md) from the direct evaluation formula to
   the sign at degree 256.
5. [Run the independent kernel](scripts/check.sh) and inspect the
   [axiom allowlist](tests/nanoda.json). CI accepts only `propext`,
   `Quot.sound` and `Classical.choice` in the exported proofs.

## Shared Lean tooling

[Roots](MlKem/Roots.lean) and [Routing](MlKem/AVX2/Routing.lean) use
`crypto_table` for finite public index identities. [Lane](MlKem/Machine/Lane.lean)
and [Barrett](MlKem/Machine/Barrett.lean) use `word_exact` and `word_bounds`
for signed arithmetic. [Source.Refinement](MlKem/Source/Refinement.lean)
uses the generic encoded-fold lemma and `word_exact` to justify reading a
zero-extended unsigned input as a signed operand. [Dot](MlKem/Dot.lean)
uses `Sequence.fold_rel` to relate a pair of residues to a complete
polynomial. The CI proof audit uses `#crypto_audit`.

[lean-crypto-automation](https://github.com/shencebebetterme/lean-crypto-automation)
is pinned as a [local Lake dependency](vendor/lean-crypto-automation/UPSTREAM).
This keeps CI independent of cross-repository credentials. The check script
verifies the SHA-256 manifest before building. Regenerate the snapshot with
the upstream `scripts/vendor.py` and review the diff when upgrading.
