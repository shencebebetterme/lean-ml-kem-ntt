# ML-KEM NTT · From x86-64 bytes to polynomials in Lean

[![Verification](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean/actions/workflows/ci.yml)
[中文导读](docs/zh.md) · [Main theorem](MlKem/Object/Refinement.lean) · [Public keys](docs/public-key.md) · [Object code](docs/object.md) · [Trace explorer](docs/trace/) · [Proof guide](docs/proof.md)

**Can an inverse NTT pass every basis test and still be wrong?**

Change one word in a copy of RustCrypto’s inverse table. Lean proves that
[all 256 unit inputs still agree](MlKem/Object/Edited.lean).
Set just one coefficient to 161 and Lean proves
[exactly 64 outputs change](MlKem/Object/Separation.lean).
The original program satisfies the polynomial product theorem below.

[![Changing the inverse table word 1628 to 1629 in a test copy changes 64 outputs on 161 times X squared. Output 2 goes from 1617 to 1591.](docs/witness.svg)](docs/object.md)

```sh
lake exe witness
```

With [elan](https://github.com/leanprover/elan), this runs the
[experiment](Witness.lean) on the checked-in bytes without a Rust build
or an AVX2 CPU. The edit is synthetic and local to the demo.
[Why 161?](MlKem/Object/Witness.lean) It is the first nonnegative operand
that changes the signed high product for these two table words.

## The result

For **every pair of 256-coefficient polynomials modulo 3329**, the checked
pipeline produces the [schoolbook convolution](MlKem/Product.lean) modulo
$X^{256}+1$. The specification accounts for the sign of terms that wrap
around degree 256. It uses no transform or twiddle table.

```lean
theorem product_correct (a b : Poly) :
    inverse (multiply (forward (load a)) (forward (load b))) =
      load (schoolbook a b)
```

Follow the [executable left-hand side](MlKem/Object/Refinement.lean) into
**five compiled arithmetic regions** of a locked RustCrypto build. Lean
decodes the instruction bytes and constants for both transforms, sign
correction, right-operand preparation and multiply-accumulation.
The [dot product theorem](MlKem/Object/Window.lean) follows 64-bit
pointers through two byte arrays. For any valid starting index, one
inverse recovers the sum of up to four products. The limit comes from a
[32-bit accumulator bound](MlKem/Machine/Accumulator.lean).

### Can those words reproduce a public key?

**88,800 bytes agree across all 75 NIST test cases** in a [pinned ACVP
KeyGen set](docs/public-key.md). RustCrypto starts from the published
test seeds. The Lean model receives independently sampled arrays. Both
produce the public bytes before the harness opens the comparison.

The [public key theorem](MlKem/PublicKey.lean) starts **after sampling**.
For every matrix, vector, error and 32-byte suffix of the specified sizes
at ranks 2, 3 and 4, the arithmetic and encoding model agrees with a
coefficient specification. This path uses forward transforms, preparation,
accumulation, [an additional SSE2 interval](MlKem/Object/Addition.lean)
and sign correction. The mathematical inverse occurs in the specification.

```sh
python3 scripts/keys.py         # one case per parameter set
python3 scripts/keys.py --all   # all 75, including the three checked-in examples
```

## Evidence

| Evidence | What a reviewer can check |
|---|---|
| [9,033 bytes in 1,524 static instructions](docs/object.md) | Six symbol-relative intervals from an uninstrumented `ml-kem 0.3.8` build, with resolved read-only data. CI regenerates them from the original crates. |
| [84 constant references](audit/src/main.rs) | A second reader decodes the archive with `iced-x86`. It checks the Lean rows, all seven branch destinations and 2,379 referenced words. |
| [512 transform outputs](MlKem/Object/Certificate.lean) | All seven layers in each direction, for arbitrary 16-bit input words and arbitrary scratch values. [The access check](MlKem/Object/Access.lean) also visits reads in dead writes. |
| [384 prepared words](MlKem/Object/Prepare.lean) | Byte shuffles separate even and odd coefficients. The output theorem checks every position in all three streams. |
| [One update for any number of terms](MlKem/Object/Mac.lean) | A loop invariant connects the decoded dword operations to the source model bit for bit. [The reduction proof](MlKem/Object/MacWords.lean) explains a compiler-generated multiply by 4,076,929,024. |
| [512 and 768 bytes per term](MlKem/Object/Cursor.lean) | The two pointers advance at different rates. A [stride edit](tests/Window.lean) passes a single product and changes the second term. |
| [759 differential records](Compare.lean) | Two Rust backends, [source quotations](MlKem/Source/Refinement.lean), the decoded pipeline and independent references. Each available backend contributes 1,053,696 intermediate words. |

**Proof boundary.** The theorems cover functional correctness of the
decoded arithmetic under [explicit entry conditions](docs/object.md).
They assume the ELF collector, the restricted instruction semantics,
disjoint buffers and a valid iterator header. Calls, copies, linking,
dispatch, timing, hash functions, sampling and the rest of the KEM are
outside the claim. The [encoding model](MlKem/Encode12.lean) is handwritten.

## Watch two correct implementations disagree

[![Recorded inverse stage 3 at register 2 lane 5](docs/trace/preview.png)](docs/trace/)

At coefficient 37, AVX2 keeps −456 + (−1230) = **−1686**. The portable path
reduces the sum to **1643**. Both words represent the same residue. On this
input 61 positions have different signed values at the third inverse layer.
Each matches its own model bit for bit.

Open [`docs/trace/index.html`](docs/trace/index.html) in a local clone,
or run `python3 scripts/bundle.py` to create the single offline file
`.build/ntt-explorer.html`. Choose a cell to trace its inputs, physical
register and field value.

[The stage theorems](MlKem/Source/Trace.lean) cover the quoted models at
every captured lane. Forward words agree exactly after reindexing. For
canonical inverse inputs the signed difference is a multiple of 3329.
The object proof checks the completed core in each direction. Compiler
scheduling can interleave work from adjacent layers.

## Reproduce

On Linux x86-64, install elan, Python 3.10+, [rustup](https://rustup.rs/)
and GNU binutils. The repository pins Lean 4.35.0 and Rust 1.94.0.

```sh
lake exe witness                # the one-word experiment
scripts/check.sh --lean         # proofs, access checks, controls and two kernel replays
python3 scripts/object_code.py --check  # rebuild the unmodified crate and compare bytes and data
python3 tests/elf.py            # independent Rust reader and ten negative controls
scripts/check.sh --all          # all proofs, source edits, object rebuild and Rust comparisons
node --test tests/trace.mjs     # check the offline explorer with Node 20+
```

`--lean` uses the checked-in evidence without Rust. The default
`scripts/check.sh` includes the object rebuild, three ACVP keys and 67 smoke records.
The full run checks 588 individual transforms, 136 multiply-accumulates
and inner products, 34 products and one table record. The portable probe
is mandatory. The measured AVX2 trace is conditional on CPU support.
The Lean instruction interpreter runs on every host.

## Review in five minutes

1. [Follow the synthetic edit](docs/object.md) into `VPMULHW` and
   [inspect the shift optimization](MlKem/Object/Rules.lean) at the inverse scale.
2. [Read the access invariant](MlKem/Object/Access.lean) and the
   [symbolic certificate](MlKem/Object/Certificate.lean). The proof
   enumerates positions while coefficients remain variables.
3. [Check the independent evaluation formula](MlKem/Evaluation.lean)
   and [the sign at degree 256](MlKem/Shift.lean).
4. [Inspect the Rust correspondence](docs/source.md), [twelve transform edits](tests/Object.lean),
   [sixteen product edits](tests/ProductObject.lean), [eight iterator checks](tests/Window.lean),
   [five addition controls](tests/Addition.lean), [public key controls](tests/key_controls.py),
   [ten source edits](tests/source.py), [ten extraction controls](tests/elf.py)
   and [trace controls](tests/negative.py).
5. [Review CI](scripts/check.sh). The audit checks theorem dependencies,
   `leanchecker` replays the modules, and [Nanoda](https://github.com/ammkrn/nanoda_lib)
   checks the [export](vendor/lean-crypto-automation/scripts/replay.py) under a [three-axiom allowlist](tests/nanoda.json).

[Lean Crypto Automation](https://github.com/shencebebetterme/lean-crypto-automation)
supplies the symbolic evaluator, checked cache, word bounds and finite-table
tactics. A [pinned snapshot](vendor/lean-crypto-automation/UPSTREAM) keeps
verification independent of cross-repository credentials. The mathematical
specification follows [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final).
