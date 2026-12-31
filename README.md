# Lean ML-KEM NTT

Verify polynomial multiplication in models of portable and AVX2 ML-KEM code, then check the delivery of public bytes.

[中文导读](docs/zh.md) · [Vectored I/O guide](docs/vectored.md) · [Public bytes](docs/public-key.md) · [Hexagon paper](https://hexagonmath.org/2612.12391v1) · [BibTeX](#citation) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **A retry started one byte early. All 802 bytes came back, but 27 differed from the original frame.**

After a short `pwritev`, the application resumed at the correct file offset using the wrong buffer slice.
Use the Linux captures to check both the write and the `preadv` readback against the frame built from
[public ML-KEM bytes](examples/encoding2.json).

## Can all the byte counts agree after a bad retry?

With Lean 4.35.0, Lake and Python 3.10+ installed, run the [offline checker](scripts/vectored.py)
from the repository root. The archived calls require no Rust build or extra Python packages.

```sh
lake build MlKem.Vectored
python3 -S scripts/vectored.py examples/vectored/body.json

# Counterexample, expected exit 1
python3 -S scripts/vectored.py examples/vectored/retry.json
```

The application prefixes the 800-byte payload with a two-byte big-endian length.
Both runs report `writeCounts` of `[743, 59]` and `readCounts` of `[1, 410, 391, 0]`.
The last read checks for EOF.

| Linux capture | First slice on retry | First file difference | `fileDifferences` | Exit |
| --- | --- | --- | ---: | ---: |
| [Correct retry](examples/vectored/body.json) | `view[229:256]` | None | 0 | 0 |
| [Early retry](examples/vectored/retry.json) | `view[228:255]` | Offset 743, expected 174, got 129 | 27 | 1 |

The JSON reports `write_bytes` at `call=1`, **the second write**.
The first 743 bytes include the length, two full 256-byte buffers and 229 bytes of
the next buffer. Resume at file offset 743 **and** index 229 in that buffer.
The [injected error](scripts/capture_vectored.py) keeps the slice length at 27 and
leaves the final 32-byte buffer intact. The file and the `preadv` readback agree on all 802 bytes.

### Save the proof and try a split header

```sh
lake build MlKem.Vectored
out=$(mktemp -d)
python3 -S scripts/vectored.py examples/vectored/body.json --write "$out/Frame.lean"
python3 -S scripts/vectored.py examples/vectored/body.json --verify "$out/Frame.lean"
python3 -S scripts/vectored.py examples/vectored/header.json
```

The [split header](examples/vectored/header.json) puts one byte of the length in each
write. It passes with `writeCounts` of `[1, 1185]`. Exit 0 certifies lossless delivery.
Exit 1 certifies a violation. For the early retry, `VectoredReplay.sameCopies` proves that
the written bytes, file and readback agree, while `changedRead` proves the read byte at
offset 743 differs from the source. Exit 2 covers invalid input, a mismatched certificate
or a file or tool error.

[Lean](MlKem/Vectored.lean) proves that a passing trace covers each position in order,
including prefixes ending inside a vector. It checks the final marker values in unused
read space and proves that decoding preserves any bytes following the frame.
The model assumes successful sequential operations on one regular file and trusts
capture and JSON decoding. It treats the payload as opaque bytes and leaves the Linux
implementation outside the proof.

[Capture, input limits and refusal certificates](docs/vectored.md) ·
[Linux capture](scripts/capture_vectored.py) · [Offline tests](tests/vectored.py)

## What the original code computes

This Lean 4 library verifies the functional correctness of polynomial multiplication in the modeled portable and AVX2 implementations of ML-KEM. It also checks public key serialization against recorded RustCrypto bytes.

[Product theorem](MlKem/Object/Refinement.lean) · [Compiler upgrade](docs/migration.md) · [Trace explorer](docs/trace/)

For **every pair of 256-coefficient polynomials modulo 3329**, the
decoded pipeline computes [schoolbook multiplication](MlKem/Product.lean)
modulo $X^{256}+1$. Terms that wrap past degree 255 change sign.

```lean
theorem product_correct (a b : Poly) :
    inverse (multiply (forward (load a)) (forward (load b))) =
      load (schoolbook a b)
```

[The left side](MlKem/Object/Refinement.lean) executes five arithmetic
intervals from a locked build of RustCrypto’s `ml-kem 0.3.8`.
[The right side](MlKem/Product.lean) uses no transforms or twiddle tables.

**What reaches the caller?** [A separate theorem](MlKem/Object/Frame.lean)
follows both 512-byte copies, sign correction and return for each transform.
It proves the destination contents and checks that three saved registers,
the return address and bytes outside the output and stack are preserved.
[See the assumptions](docs/calls.md) on buffers and `memcpy`.

[The inner product proof](MlKem/Object/Window.lean) follows 64-bit pointers
through two byte arrays and proves that one inverse recovers a sum of up
to four products. The limit comes from a [32-bit accumulator bound](MlKem/Machine/Accumulator.lean).

## Can the model reproduce a public key?

**All 88,800 bytes agree** across the 75 cases in a
[pinned NIST ACVP KeyGen set](docs/public-key.md).
RustCrypto receives the published test seeds. Lean receives independently
sampled arrays. Neither program receives the expected public bytes.

[The public key theorem](MlKem/Object/Client.lean) starts **after sampling**.
For ranks 2, 3 and 4, the same executable Lean model connects the forward
calls, byte-addressed matrix products, addition, nine compiled packing loops
and the 32-byte suffix to a [coefficient specification](MlKem/PublicKey.lean).
The proof covers arbitrary inputs of the prescribed types.

```sh
python3 scripts/keys.py        # one case per parameter set
python3 scripts/keys.py --all  # all 75 on the default build
```

## Replay the last encoding step

[Three public records](examples) pair the 256-word rows *before* serialization
with actual RustCrypto output. The [capture](scripts/public_rows.py) obtains
rows from the Lean arithmetic model without giving it the expected bytes.
It independently compares the Rust output with the public ACVP preview.
Run `python3 scripts/keys.py` and `python3 scripts/public_rows.py` to reproduce
them, or check the archived records offline.

```sh
lake build
out=$(mktemp -d)
python3 scripts/encoding.py examples/encoding2.json --write "$out/Bytes.lean"
python3 scripts/encoding.py examples/encoding2.json --verify "$out/Bytes.lean"
python3 scripts/encoding.py examples/changed-tail.json  # exit 1
```

For ranks 2, 3 and 4 the [packing theorem](MlKem/Object/PackingReplay.lean)
connects both linked encoder models to the byte specification for any
padding. Kernel reduction checks the concrete equality (exit 0) or the
first differing byte and rejection by both encoders (1). Changing the last
suffix byte of the 800-byte record exposes byte 799. Bad input, proof
mismatch and tool errors exit 2.

The [verifier](scripts/encoding.py) compares freshly generated proof bytes,
including the input SHA-256, and runs only regenerated source. The certificate
covers the supplied public rows, 32-byte suffix and output. Their provenance,
JSON decoding, source extraction, sampling and execution remain external.
Use public test records only.

## A regression test for the inverse transform

**Can an inverse NTT pass every basis test and still be wrong?**

Change one word in a test copy of RustCrypto’s inverse table. Lean proves
that [all 256 unit inputs still agree](MlKem/Object/Edited.lean).
Now try $161X^2$. Lean proves that
[exactly 64 outputs change](MlKem/Object/Separation.lean).

[Compare the 64 changed positions](docs/witness.svg) · [Read the object-code proof](docs/object.md)

```sh
lake exe witness
```

Run the [experiment](Witness.lean) with [elan](https://github.com/leanprover/elan).
No Rust build or AVX2 CPU is required. [Why 161?](MlKem/Object/Witness.lean)
It is the first nonnegative operand that changes the signed high product
for these two table words. The edit is synthetic and local to the demo.

## What survived a compiler upgrade?

With the same lockfile, Rust 1.95.0 changed all nine packing loops.
One SSE2 iteration now writes **12 bytes**. The old scalar loop writes
**6**. [Lean proves](MlKem/Object/SsePack.lean) that one new iteration
matches two old ones, including the exit decision. [Both encoders](MlKem/Object/Migration.lean)
agree on **every input byte image**, even with noncanonical coefficients.

| Checked instructions | Rust 1.94.0 | Rust 1.95.0 |
|---|---:|---:|
| [Registry archive](docs/object.md) · six arithmetic intervals and [transform calls](docs/calls.md) | 1,576 | 1,576 |
| [Linked client](docs/public-key.md#inside-the-linked-client) · five arithmetic intervals, forward calls, packing and suffix | 1,257 | 1,345 |
| [Packing subset](docs/migration.md) · nine loops and selected setup | 197 | 285 |

The [two archive readers](audit/src/main.rs) reused the same arithmetic
rows. [Cross-checking each executable against the other layout](tests/migration.py)
fails on both builds. Each matched all 75 public keys with its own layout.

These counts overlap. The proofs assume ELF correspondence, restricted
instruction semantics and [local memory contracts](docs/calls.md).
They omit the remaining caller code, libc, dispatch, general ABI behavior,
timing, hashing, sampling and full KEM correctness.

## Watch two correct implementations disagree

[Explore the recorded stages](docs/trace/) · [Stage 3, register 2, lane 5](docs/trace/preview.png)

At coefficient 37 the AVX2 path keeps −456 + (−1230) = **−1686**.
The portable path reduces the sum to **1643**. Both words represent the
same residue. On this input 61 positions differ at the third inverse
layer. Each matches its own model bit for bit.

Open [the viewer](docs/trace/index.html) in a local clone or run
`python3 scripts/bundle.py` for a single offline HTML file. Choose a
cell to trace its inputs, physical register and field value.
[The stage theorems](MlKem/Source/Trace.lean) concern the quoted source
models. The object proof checks the completed cores, allowing compiler
scheduling to interleave layers.

## Reproduce

[Manual verification workflow](https://github.com/shencebebetterme/lean-ml-kem-ntt/actions/workflows/ci.yml)

[Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-ml-kem-ntt)

The full check uses Linux x86-64, elan, Python 3.10+, [rustup](https://rustup.rs/)
and GNU binutils. Lean 4.35.0 and Rust 1.94.0 are pinned. The full run
also needs the [second compiler](docs/migration.md#replay-the-migration).

```sh
scripts/check.sh --lean        # proofs, controls, leanchecker and Nanoda
python3 tests/linked.py        # inspect the default client and nine local edits
rustup toolchain install 1.95.0 --profile minimal --no-self-update
scripts/check.sh --all         # both builds, source edits, ACVP and differential tests
node --test tests/trace.mjs    # check the offline explorer with Node 20+
```

The [759 differential records](Compare.lean) include 588 transform calls,
136 multiply-accumulates and inner products, 34 products and a table record.
Each available backend contributes 1,053,696 intermediate words.
The portable probe always runs. Live AVX2 traces require CPU support.

<details>
<summary>Review the proof and its failure cases</summary>

1. Use the [proof guide](docs/proof.md) to check the
   [evaluation formula](MlKem/Evaluation.lean) and
   [the sign at degree 256](MlKem/Shift.lean).
2. [Follow the synthetic edit](docs/object.md) into `VPMULHW`. Inspect the
   [access invariant](MlKem/Object/Access.lean) and
   [symbolic certificate](MlKem/Object/Certificate.lean). Coefficients
   remain variables as the proof enumerates positions.
3. Inspect the [384 prepared words](MlKem/Object/Prepare.lean),
   [accumulator invariant](MlKem/Object/Mac.lean), [512- and 768-byte
   pointer steps](MlKem/Object/Cursor.lean) and [modular addition](MlKem/Object/Addition.lean).
4. Try the [source](tests/source.py), [archive](tests/elf.py),
   [transform](tests/Object.lean), [call](tests/Frame.lean), [product](tests/ProductObject.lean),
   [iterator](tests/Window.lean), [addition](tests/Addition.lean),
   [scalar](tests/Encoder.lean), [SSE2](tests/Migration.lean), [key](tests/key_controls.py) and
   [trace](tests/negative.py) controls.
5. [CI](scripts/check.sh) runs the axiom audit and `leanchecker`.
   [Nanoda](https://github.com/ammkrn/nanoda_lib) replays the
   [checked export](vendor/lean-crypto-tactics/scripts/replay.py)
   under a [three-axiom allowlist](tests/nanoda.json).

</details>

[Lean Crypto Tactics](https://github.com/shencebebetterme/lean-crypto-tactics)
supplies symbolic execution, a verified cache, word bounds and finite-table
tactics. A [pinned snapshot](vendor/lean-crypto-tactics/UPSTREAM)
avoids cross-repository credentials. See the [Rust correspondence](docs/source.md)
and [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final).

## Citation

Ce Shen. [Reusing RustCrypto ML-KEM Proofs Across Compiler Builds with lean-ml-kem-ntt](https://hexagonmath.org/2612.12391v1). Hexagon, 2026.

[PDF](https://hexagonmath.org/pdf/2612.12391v1) · [Download BibTeX](https://hexagonmath.org/api/bibtex/2612.12391v1)

```bibtex
@misc{hexagon:2612.12391v1,
  title={{Reusing RustCrypto ML-KEM Proofs Across Compiler Builds
          with lean-ml-kem-ntt}},
  author={{Ce Shen}},
  key={hexagon:2612.12391v1},
  howpublished={Hexagon preprint hexagon:2612.12391v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12391v1}
}
```
