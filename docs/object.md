# The arithmetic and transform calls in the Rust archive

[Object.product_correct](../MlKem/Object/Refinement.lean) uses a different
left-hand side from the [source proof](../MlKem/Source/Refinement.lean).
Five instruction streams drive the arithmetic. The coefficient product
on the right remains the same [signed schoolbook convolution](../MlKem/Product.lean).

| Pinned build of `ml-kem 0.3.8` | Symbol-relative interval | Bytes | Static instructions | Executed vector writes |
|---|---|---:|---:|---:|
| `montgomery::avx2::ntt` | `[0x23, 0x92f)` | 2,316 | 422 | 652 |
| `montgomery::avx2::ntt_inverse` | `[0x25, 0xb06)` | 2,785 | 504 | 734 |
| `module_lattice::montgomery::canonicalize` | `[0xa, 0x7d8)` | 1,998 | 293 | 290 |
| `PreparedNtt::new::new_avx2` | `[0x1b, 0xf1)` | 214 | 37 | 220 |
| `accumulate::accumulate_avx2` | `[0x7, 0x2e2)` | 731 | 107 | 33 + 256k + 226 |
| **Product subtotal** | | **8,044** | **1,363** | |
| `module_lattice::montgomery::add` | `[0xb, 0x3e8)` | 989 | 161 | 161 |
| **Six arithmetic intervals** | | **9,033** | **1,524** | |
| [Transform and sign entry and exit code](calls.md) | six adjacent intervals | 190 | 52 | |
| **Static total** | | **9,223** | **1,576** | |

The two transform cores begin after the input copy. Both stop before the output
copy and the call that normalizes signs. [The wrapper proof](calls.md) checks
those transfers and the return using a local call contract. The vector arithmetic includes
all seven layers in each direction, the intermediate inverse reduction,
the final forward reduction and the inverse scale. Loop counters and
address setup contribute to the static counts. Each loop executes its
34 vector instructions eight times. The last column counts one execution
of a region, with `k` term pairs in the accumulator. [The transform counts](../MlKem/Object/Certificate.lean)
and [the other product counts](../MlKem/Object/Refinement.lean) are checked by Lean.
The static total counts each interval once, even when the product calls it
more than once.

The [linked executable check](public-key.md#inside-the-linked-client)
rechecks five arithmetic intervals, the forward and sign wrappers, nine packing
loops and three suffix copies in the public API client. Its counts overlap with
the archive totals above.

The [public key](public-key.md) uses the addition interval in place of the
inverse transform. [Its decoder](../MlKem/Object/Addition.lean) accepts
two 512-byte input regions at RSI and RDX and a separate aligned 512-byte
temporary at RSP. Each group of eight words receives two `PADDW` operations.
The first adds the pair, the second adds the bit pattern 62207 for −3329.
For canonical inputs the exact signed result lies in [−3329, 3327].
The sign correction then computes the modular sum. [Five controls](../tests/Addition.lean)
include reading one buffer twice and changing a single word in constant data.

## What runs between the transforms?

The source model is the intermediate specification in an equality proof.
The executable left side of `Object.product_correct` runs the following
components on the decoded data.

1. Apply the forward core and the [SSE2 sign correction](../MlKem/Object/Canonical.lean)
   to each input. The XMM code extracts the sign with a 15-bit arithmetic
   shift, masks it with 3329 and adds the result. In the final eight words
   the compiler commutes both the mask and the sum. The proof permits
   precisely those swaps. Stack slots include the red zone below RSP.
   The three instructions at `0x2b3` materialize a pointer in a separate
   eight-byte slot. Their bytes are fixed and they have no vector effect.
2. [Prepare the right input](../MlKem/Object/Prepare.lean). Each of eight
   iterations loads 32 words. The two halfword shuffles, byte shuffle,
   blends and qword permutations split them into even and odd coefficients.
   A byte mask is accepted only when it selects contiguous little-endian
   word pairs within each 128-bit half. Its register must stay fixed
   throughout the loop. The proof checks all 384 prepared words against
   the Montgomery factors derived from the field roots.
3. [Decode the accumulator](../MlKem/Object/MacDecode.lean) at dword
   granularity. The fixed scalar bytes establish the two inner strides,
   branch destinations and byte strides 512 and 768 for successive terms.
   [The iterator proof](../MlKem/Object/Window.lean) connects reads from
   a byte-addressed slice to a list of pairs. A zeroed register and two
   128-dword arrays form [the loop invariant](../MlKem/Object/Mac.lean).
   The left pair is split with a blend and a logical shift. The three
   prepared streams use signed extension. [The update certificate](../MlKem/Object/MacCertificate.lean)
   checks both outputs at each of 128 positions with the accumulator symbolic.
4. The final reduction contains a multiply by **4,076,929,024**. That
   constant is `62209 << 16`. The high half of the wrapping product gives
   precisely the low 16 bits of multiplication by −3327. `VPMADDWD` then
   multiplies the signed low word by −3329. The other word in the constant
   is zero. [The proof](../MlKem/Object/MacWords.lean) shows that extracting
   the result halves agrees with the two source reductions on every pair
   of dwords, including negative values.
5. Sign-correct the products, execute the inverse core and sign-correct
   its output. [`Mac.correct`](../MlKem/Object/Mac.lean) holds for any list
   in the word model. [The field argument](../MlKem/Machine/Accumulator.lean)
   uses an upper bound of four pairs and canonical inputs. The result is
   [`Object.dot_correct`](../MlKem/Object/Refinement.lean).

The shared [read checker](../vendor/lean-crypto-automation/CryptoAutomation/Access.lean)
validates the initialized slots and the width of every modeled lane read
in each region. It also checks each of the accumulator's three segments,
using the inputs described by their boundaries. Constant propagation of
the shuffle mask and the zero idiom for VPXOR occur in the decoder.
The read checker sees the resulting lane operations.

## Why test a second product?

Move the left pointer by 514 bytes instead of 512. Nothing changes for
one term because the increment follows the load. With a second term the
same edit changes the result. [The test](../tests/Window.lean) also checks a
770-byte right stride, a shifted base, an incorrect starting field, an
early exit, the empty range and unaligned slices near the address limit.

[`Window.dot_correct`](../MlKem/Object/Window.lean) runs the decoded
multiply-accumulator against byte arrays. Its result is an `Option`.
The theorem proves that the loop exits **and** its result is precisely
`some (load (dotSpec ps))`. The proof works in three steps.

1. [Build the two slices](../MlKem/Object/Bytes.lean) from arbitrary input
   words, using the decoded preparation program for the right side. Their
   active byte intervals may appear in either order. They must be disjoint,
   with their one-past addresses representable in 64 bits. A little-endian
   read at each legal offset recovers the intended 16-bit value, regardless
   of the bytes outside the slices.
2. [Reconstruct the cursor](../MlKem/Object/Cursor.lean) from the checked
   scalar pattern. The iterator provides 64-bit values at offsets 0 and 16
   for the two base pointers, and at 32 and 40 for the current and end
   indices. For index $i$, `RDX` is the left base plus $512i$. The setup
   for `RSI` adds $(i+2i)2^8+512$ to the right base. Four memory operands
   supply each dword lane $j<128$.

   | Address | Input |
   |---|---|
   | `RDX + 4j` | Two consecutive 16-bit words |
   | `RSI + 2j − 512` | Prepared even word |
   | `RSI + 2j − 256` | Prepared odd word |
   | `RSI + 2j` | Prepared odd word multiplied by the factor |

3. [Execute the outer loop](../MlKem/Object/Window.lean). The initial
   unsigned comparison skips the body for an empty range. Each iteration
   uses the old pointers, then advances by 512 and 768 and tests the updated
   index. Induction shows that the instruction interpreter with these
   memory reads produces the **same whole register file** as the list
   fold and never exhausts its step budget. This part holds for any valid
   slice length. The four-term bound enters with the field interpretation.

The [runtime comparison](../Compare.lean) repeats all 136 MAC and dot cases
with a start index of three and nonzero scratch, header padding and
out-of-slice bytes. It checks both outputs separately against Rust.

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

The threshold is $4 \times 65536 = 262144$. This explains the first
different multiply. To find out whether the difference survives the
remaining rounds, Lean checks a second proof.

* [`edit_core`](../MlKem/Object/Edited.lean) decodes the modified image.
  Its symbolic rules give a new meaning to just one cell in the first
  layer. All subsequent layers use that modified state. A fresh certificate
  checks every output of this program for arbitrary inputs and scratch.
* [`units`](../MlKem/Object/Edited.lean) proves equality of the entire
  two output vectors on each unit input. The local high-half equality above
  makes the first-layer substitution a no-op on those inputs.
* [`separates`](../MlKem/Object/Separation.lean) proves that for $161X^2$,
  output 2 moves from 1617 to 1591 and **exactly** the indices
  $2,6,10,\ldots,254$ change. The theorem refers to both decoded programs.
  To limit reduction cost, `sample_eq` first proves that a 16-by-16
  cache preserves all reads. The kernel evaluates the concrete statement.

The [executable experiment](../Witness.lean) separately obtains those 64
indices by trying the original certificate on the edited program. A
missing symbolic match alone could mean that the rules are incomplete.
Here the checked output difference settles that question. Extending a
basis argument to all inputs would also require proving linearity of the
edited word program.

## Reproduce the object

```sh
python3 scripts/object_code.py --check
python3 tests/elf.py
lake build MlKem.Object.Separation MlKem.Object.Access
lake env lean -DwarningAsError=true --run tests/Object.lean
lake env lean -DwarningAsError=true --run tests/ProductObject.lean
lake build MlKem.Object.Window MlKem.PublicKey
lake env lean -DwarningAsError=true --run tests/Addition.lean
lake env lean -DwarningAsError=true --run tests/Window.lean
lake exe witness
```

[The manifest](../object/Cargo.toml) pins the two registry dependencies
without a probe, a source patch or target-specific assembly wrappers.
Cargo uses release mode, one code generation unit, Rust 1.94.0
(`4a4ef493e3a1488c6e321570238084b38948f6db`) and the explicit
`x86_64-unknown-linux-gnu` target. [A small library](../object/src/lib.rs)
pulls in the release crate. The [ACVP client](../object/src/bin/public.rs)
uses the public API from this same manifest. The [Rust 1.95.0 build](migration.md)
matches the same archive instructions, data and call targets. Its linked
packing loops have a separate decoder and equivalence proof.

[The collector](../scripts/object_code.py) selects the single object in
the `ml_kem` archive with GNU `ar`. It reads ELF64 symbol and relocation
records, asks GNU `objdump` for instruction boundaries and checks that
the bytes concatenate to the entire selected section interval without
gaps. For `R_X86_64_PC32` it follows the relocation to a read-only section.
The target is the symbol value plus the explicit addend plus four, as
these instructions end in a four-byte displacement. The bytes retain their
original zero placeholders. Each row includes the referenced data, from a single word to a 256-word
table, as little-endian halfwords.

CI compares the [transform bytes](../MlKem/Object/Generated.lean),
[product bytes](../MlKem/Object/ProductData.lean) and
[addition bytes](../MlKem/Object/AdditionData.lean), including resolved data. The SHA-256 comments describe the text intervals
only. Symbol hashes, paths and unrelated sections can vary. The proof is
specific to the compiled intervals and associated data. A compiler upgrade
requires review and a fresh check.

## Would a matching text hash catch a different constant?

A relocation can point to the next in-bounds word while leaving the
instruction bytes unchanged. One [regression test](../tests/elf.py) does
exactly this in a data-only copy of the archive. The reader reports
`forward +0x2c referenced words differ`. Another moves an instruction
boundary while preserving the concatenated bytes.

Two implementations check the correspondence in opposite directions.

* The Python collector above uses GNU tools to recover the six intervals,
  verifies the ELF permissions and emits Lean declarations.
* [Lean](../tests/Rows.lean) exports the actual values of those declarations.
  [A Rust reader](../audit/src/main.rs) opens the Cargo archive with
  `object`, finds the function symbols and decodes each complete function
  with `iced-x86`. It derives displacement locations and operand widths from
  the decoded instructions. For the eight `LEA` table bases it uses the
  explicit 512- or 256-byte span consumed by the corresponding loop.
  The reader resolves every relocation from its symbol, addend and distance
  to the next instruction. It compares each instruction and each referenced
  word, rejecting missing, duplicate or extra evidence.

The Rust reader also checks the [six extra entry and exit intervals](calls.md).
Together these contain **1,576 instructions**, **7 conditional branches**,
**6 calls**, **84 data relocations** and **2,379 halfword references**.
Repeated references count again. Twelve controls cover the two cases above,
a table edit, dropped data, omitted or extra rows, writable constants, an
incorrect relocation type, an overlong range, a misplaced displacement,
a different call target and a changed call addend. The test never executes
the changed files.

Both readers use the same pinned build and arithmetic interval choices.
This comparison tests the extraction boundary. The kernel accepts the
literal rows as input, and the Rust reader does not prove ISA semantics.

## Inside the two transform cores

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
   The composition theorems connect the decoded arithmetic to the field
   interpretation through the word-level equalities above.

The instruction definitions use [Intel's architecture manuals, volume 2](https://www.intel.com/content/www/us/en/developer/articles/technical/intel-sdm.html)
as a reference. This project supplies its own restricted semantics.

## What a reviewer still needs to trust

* The Rust installation, Cargo build, object and interval selection, GNU
  tools, relocation resolution and conversion to Lean literals are outside
  the kernel. The data and code are reproducible from pinned sources.
* The core assumes an aligned, allocated, disjoint frame, correctly bound
  read-only constants and a completed 512-byte input copy. [Frame.correct](calls.md)
  derives alignment and the input transfer under caller and external `memcpy`
  contracts. Stack arithmetic uses vector slots, with byte views for the
  transform boundary and the iterator. The models omit general memory
  safety, CPU availability, full ABI and x86-64 semantics.
* Calls outside the transform and sign wrappers, runtime dispatch,
  the loader and generated code outside these intervals remain unchecked.
  Buffer transfers between other regions use Lean vectors. For preparation, the saved pointers
  refer to the input and output and R15 starts at zero after the memset.
  For accumulation the caller provides a four-field view of a valid
  iterator over disjoint, allocated slices. The theorem checks address
  arithmetic and input reads given this layout. Descriptor construction,
  the stack and calls are separate from that byte view.
* [The runtime comparison](../Compare.lean) evaluates the decoded words on
  every transform, product and dot-product case. The 588 individual
  transforms also run through the [caller model](../MlKem/Object/Frame.lean). The hardware probes are
  built separately with instrumentation and may have different code layout.
  Runtime evidence and object theorems have different scopes.
* [Twelve controls](../tests/Object.lean) cover malformed encodings,
  invalid memory operands and well-formed edits to data, blends, shifts
  and shuffles. The expected symbolic and concrete counts are checked.
* [Sixteen further controls](../tests/ProductObject.lean) exercise stack
  separation, sign-mask order, paired-byte shuffles, prepared factors,
  iterator geometry, input and output blends, and the reduction constant.
  A failed symbolic match is evidence of a missing certificate. Concrete
  differences are checked separately for the mask, shift and factor edits.
