# ML-KEM NTT · From x86-64 bytes to polynomials in Lean

[![Verification](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/shencebebetterme/rustcrypto-ml-kem-ntt-lean/actions/workflows/ci.yml)
[中文导读](docs/zh.md) · [Product theorem](MlKem/Object/Refinement.lean) · [Public bytes](docs/public-key.md) · [Proof guide](docs/proof.md) · [Trace explorer](docs/trace/)

**Can an inverse NTT pass every basis test and still be wrong?**

Change one word in a test copy of RustCrypto’s inverse table. Lean proves
that [all 256 unit inputs still agree](MlKem/Object/Edited.lean).
Now try $161X^2$. Lean proves that
[exactly 64 outputs change](MlKem/Object/Separation.lean).

[![Changing the inverse table word 1628 to 1629 in a test copy changes 64 outputs on 161 times X squared. Output 2 goes from 1617 to 1591.](docs/witness.svg)](docs/object.md)

```sh
lake exe witness
```

Run the [experiment](Witness.lean) with [elan](https://github.com/leanprover/elan).
No Rust build or AVX2 CPU is required. [Why 161?](MlKem/Object/Witness.lean)
It is the first nonnegative operand that changes the signed high product
for these two table words. The edit is synthetic and local to the demo.

## What the original code computes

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
A [second theorem](MlKem/Object/Window.lean) follows 64-bit pointers
through two byte arrays and proves that one inverse recovers a sum of up
to four products. The limit comes from a [32-bit accumulator bound](MlKem/Machine/Accumulator.lean).

## Can the model reproduce a public key?

**All 88,800 bytes agree** across the 75 cases in a
[pinned NIST ACVP KeyGen set](docs/public-key.md).
RustCrypto receives the published test seeds. Lean receives independently
sampled arrays. Neither program receives the expected public bytes.

[The public key theorem](MlKem/Object/Key.lean) starts **after sampling**.
For ranks 2, 3 and 4, it connects matrix arithmetic, nine compiled packing
loops and the 32-byte suffix copy to a coefficient specification.
The proof works for arbitrary inputs of the prescribed types.

```sh
python3 scripts/keys.py        # one case per parameter set
python3 scripts/keys.py --all  # all 75, including the three checked-in examples
```

### Which instructions did the proof use?

| Artifact | Static coverage | How to check |
|---|---|---|
| [Registry archive](docs/object.md) | **9,033 bytes** · 1,524 instructions | Rebuild six arithmetic intervals. [Two readers](audit/src/main.rs) compare bytes, branch targets and the words behind 84 relocations. |
| [Linked test executable](docs/public-key.md#inside-the-linked-client) | **7,153 bytes** · 1,229 instructions | Recheck five of those arithmetic intervals after linking, then [check packing and suffix copies](tests/linked.py) in the client used for the ACVP run. |

The counts overlap. Both checks rely on ELF extraction, restricted
instruction semantics and [entry conditions](docs/object.md).
Calls, inter-region copies, dispatch, ABI, timing, hashing, sampling
and full KEM correctness remain outside the proofs.

## Watch two correct implementations disagree

[![Recorded inverse stage 3 at register 2 lane 5](docs/trace/preview.png)](docs/trace/)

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

The full check uses Linux x86-64, elan, Python 3.10+, [rustup](https://rustup.rs/)
and GNU binutils. Lean 4.35.0 and Rust 1.94.0 are pinned.

```sh
scripts/check.sh --lean        # proofs, controls, leanchecker and Nanoda
python3 tests/linked.py        # inspect the release executable and seven local edits
scripts/check.sh --all         # add rebuilds, source edits, ACVP and differential tests
node --test tests/trace.mjs    # check the offline explorer with Node 20+
```

The [759 differential records](Compare.lean) include 588 transforms,
136 multiply-accumulates and inner products, 34 products and a table record.
Each available backend contributes 1,053,696 intermediate words.
The portable probe always runs. Live AVX2 traces require CPU support.

<details>
<summary>Review the proof and its failure cases</summary>

1. [Check the evaluation formula](MlKem/Evaluation.lean) and
   [the sign at degree 256](MlKem/Shift.lean).
2. [Follow the synthetic edit](docs/object.md) into `VPMULHW`. Inspect the
   [access invariant](MlKem/Object/Access.lean) and
   [symbolic certificate](MlKem/Object/Certificate.lean). Coefficients
   remain variables as the proof enumerates positions.
3. Inspect the [384 prepared words](MlKem/Object/Prepare.lean),
   [accumulator invariant](MlKem/Object/Mac.lean), [512- and 768-byte
   pointer steps](MlKem/Object/Cursor.lean) and [modular addition](MlKem/Object/Addition.lean).
4. Try the [source](tests/source.py), [archive](tests/elf.py),
   [transform](tests/Object.lean), [product](tests/ProductObject.lean),
   [iterator](tests/Window.lean), [addition](tests/Addition.lean),
   [packing](tests/Encoder.lean), [key](tests/key_controls.py) and
   [trace](tests/negative.py) controls.
5. [CI](scripts/check.sh) runs the axiom audit and `leanchecker`.
   [Nanoda](https://github.com/ammkrn/nanoda_lib) replays the
   [checked export](vendor/lean-crypto-automation/scripts/replay.py)
   under a [three-axiom allowlist](tests/nanoda.json).

</details>

[Lean Crypto Automation](https://github.com/shencebebetterme/lean-crypto-automation)
supplies symbolic execution, a verified cache, word bounds and finite-table
tactics. A [pinned snapshot](vendor/lean-crypto-automation/UPSTREAM)
avoids cross-repository credentials. See the [Rust correspondence](docs/source.md)
and [FIPS 203](https://csrc.nist.gov/pubs/fips/203/final).
