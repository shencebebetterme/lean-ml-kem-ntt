# From an unmodified Rust crate to two checked AVX2 cores

[Object.product_correct](../MlKem/Object/Refinement.lean) uses a different
left-hand side from the [source proof](../MlKem/Source/Refinement.lean).
Two lists of instruction bytes drive the transforms. The coefficient product
on the right remains the same [signed schoolbook convolution](../MlKem/Product.lean).

| Pinned build of `ml-kem 0.3.8` | Symbol-relative interval | Bytes | Static instructions | Executed vector writes |
|---|---|---:|---:|---:|
| `montgomery::avx2::ntt` | `[0x23, 0x92f)` | 2,316 | 422 | 652 |
| `montgomery::avx2::ntt_inverse` | `[0x25, 0xb06)` | 2,785 | 504 | 734 |

Both intervals begin after the input copy. Both stop before the output
copy and the call that normalizes signs. The vector arithmetic includes
all seven layers in each direction, the intermediate inverse reduction,
the final forward reduction and the inverse scale. Loop counters and
address setup contribute to the static counts. Each loop executes its
34 vector instructions eight times.

## A counterexample to relying on basis tests

Run `lake exe witness`. The demo copies the checked inverse image and adds
one to its first short-layer multiplier. The code and the companion table
stay unchanged. This is a synthetic regression, with no claim of a defect
in RustCrypto.

[![Table edit, unit inputs and the 64 changed coefficients](witness.svg)](../Witness.lean)

For a unit vector the first difference operand is −1, 0 or 1. For each
of those words, the signed high half of the product is identical with
either multiplier. The [local Lean proof](../MlKem/Object/Witness.lean)
finds the first nonnegative operand that distinguishes them.

| Operand | Product with 1628 | Product with 1629 | Signed high halves |
|---:|---:|---:|---|
| 1 | 1,628 | 1,629 | 0 and 0 |
| 161 | 262,108 | 262,269 | 3 and 4 |

The threshold is $4 \times 65536 = 262144$. The [executable experiment](../Witness.lean)
compares both complete output vectors for every unit input, then sets
only coordinate 2 to 161. The changed indices are $2,6,10,\ldots,254$.
The symbolic comparison independently returns the same set. Failure to
name a symbolic output alone could also mean the matching rules are
incomplete. The concrete difference establishes that this edit changes
the computation. A basis argument for two linear maps would require
linearity of the edited word program as well.

## Reproduce the object

```sh
python3 scripts/object_code.py --check
lake build MlKem.Object.Refinement MlKem.Object.Access
lake env lean -DwarningAsError=true --run tests/Object.lean
lake exe witness
```

[The manifest](../object/Cargo.toml) pins the two registry dependencies
without a probe, a source patch or target-specific assembly wrappers.
Cargo uses release mode, one code generation unit, Rust 1.94.0
(`4a4ef493e3a1488c6e321570238084b38948f6db`) and the explicit
`x86_64-unknown-linux-gnu` target. The sole purpose of [the client](../object/src/lib.rs)
is to have Cargo build the library in that configuration.

[The collector](../scripts/object_code.py) selects the single object in
the `ml_kem` archive with GNU `ar`. It reads ELF64 symbol and relocation
records, asks GNU `objdump` for instruction boundaries and checks that
the bytes concatenate to the entire selected section interval without
gaps. For `R_X86_64_PC32` it follows the relocation to a read-only section.
The target is the symbol value plus the explicit addend plus four, as
these instructions end in a four-byte displacement. The bytes retain their
original zero placeholders. The row also carries the referenced word,
sixteen words or 256-word table in little-endian order.

CI compares the complete [generated Lean file](../MlKem/Object/Generated.lean),
including resolved data. The SHA-256 comments describe the text intervals
only. Symbol hashes, paths and unrelated sections can vary. The proof is
specific to the compiled intervals and associated data. A compiler upgrade
requires review and a fresh check.

## Inside the proof

1. [Decode](../MlKem/Object/Decode.lean) reads VEX fields, ModR/M, SIB,
   displacements and immediates. The accepted subset uses 256-bit vectors
   with sixteen 16-bit lanes. The decoder checks the counter setup,
   table registers, alignment of modeled frame accesses and the exact
   branch displacement. It follows the back edge until `RAX = 256`.
   `decoded` proves success for each pinned input. Unsupported forms
   fail, so an absent instruction stream cannot produce an identity proof.
2. [Access](../MlKem/Object/Access.lean) checks each read of each executed
   write against the preceding writes and initial input slots. It also
   constrains lane and frame indices. This includes results later overwritten.
3. [Rules](../MlKem/Object/Rules.lean) names an intermediate by its logical
   round and coefficient index. The proof establishes that expanding a name
   by one round gives that coefficient. It justifies commuting addition and
   multiplication, adding the negative Barrett constant and implementing
   Montgomery scaling with shifts by 9 and 7.
4. [The shared symbolic evaluator](../vendor/lean-crypto-automation/CryptoAutomation/Symbolic.lean)
   tries those names after each operation. An expression can be replaced
   only after comparison with the proved expansion. The guess function
   needs no correctness assumption. [Caching](../vendor/lean-crypto-automation/CryptoAutomation/Replay.lean)
   preserves every register read, including indices outside its window.
5. [The certificate](../MlKem/Object/Certificate.lean) checks the even
   and odd indices separately to bound peak memory. All 512 position
   checks use `decide +kernel`. The inputs remain symbolic.
6. [Refinement](../MlKem/Object/Refinement.lean) instantiates the result
   for arbitrary 16-bit input lanes and arbitrary initial scratch contents.
   The composition theorems add the modeled sign correction, prepared
   multiply-accumulate and the field interpretation.

The instruction definitions use [Intel's architecture manuals, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
as a reference. This project supplies its own restricted semantics.

## What a reviewer still needs to trust

* The Rust installation, Cargo build, object and interval selection, GNU
  tools, relocation resolution and conversion to Lean literals are outside
  the kernel. The data and code are reproducible from pinned sources.
* The model assumes an aligned, allocated, disjoint frame, correctly bound
  read-only constants and a completed 512-byte input copy. The model
  operates on vector slots. It does not prove the ABI, general memory
  safety, instruction feasibility on a given processor or the complete
  semantics of x86-64.
* Entry, exit, calls, dispatch, linking and generated instructions outside
  these intervals remain unchecked at the object level. The multiplication
  and sign correction in the end-to-end result use the source-level word
  model. The proof gives functional equality for this composition.
* [The runtime comparison](../Compare.lean) evaluates the decoded words on
  every transform, product and dot-product case. The hardware probes are
  built separately with instrumentation and may have different code layout.
  Runtime evidence and object theorems have different scopes.
* [Twelve controls](../tests/Object.lean) cover malformed encodings,
  invalid memory operands and well-formed edits to data, blends, shifts
  and shuffles. The expected symbolic and concrete counts are checked.
