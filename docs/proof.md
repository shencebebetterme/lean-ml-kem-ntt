# From lane arithmetic to polynomial multiplication

The central question is whether the chosen coefficient order, scale and sign
give the required polynomial product. Two mutually inverse functions could
still share a wrong permutation. This proof therefore includes a direct formula
for each transformed coefficient and a separate convolution reference.

[The byte-level proof](object.md) uses this mathematics through two
interfaces. [`transform_eq`](../MlKem/Object/Refinement.lean) relates each
compiled transform and sign correction to the layer model.
[`Mac.correct`](../MlKem/Object/Mac.lean) relates the compiled product
regions to the same accumulator used in the source proof. Both statements
hold for arbitrary word inputs. Interpreting those words as field elements
requires the bounds below.

[The transform contract](calls.md) lifts each direction to a caller
with byte buffers and a stack. [A second result](public-key.md) composes
forward calls, the byte-addressed accumulator, an SSE2 addition region
and the linked encoders to reach public bytes from sampled inputs.

```mermaid
flowchart TD
  H["Transform call and buffer contract"] --> O["Five compiled arithmetic intervals"]
  O --> A
  O --> W
  Q["Quoted Rust arithmetic"] --> S["Bit-vector operators"]
  S --> B["Bounds and field residues"]
  I["In-place iteration"] --> P["Portable layers"]
  B --> P
  B --> A["AVX2 layers"]
  R["Packed register shuffles"] --> A
  A --> T["Field NTT and inverse"]
  P --> T
  T --> E["Even and odd evaluation"]
  E --> C["Product in each quadratic component"]
  W["Prepared i32 accumulation"] --> C
  N["Negacyclic shift and sign"] --> C
  C --> F["Exact equality with schoolbook coefficients"]
```

## 1. Fix the reference without using a transform

For $a,b \in (\mathbb Z/3329\mathbb Z)^{256}$ and $i<256$,
[`schoolbook_coeff`](../MlKem/Product.lean) states

$$
c_i=\sum_{j=0}^{i} a_j b_{i-j}
-\sum_{j=i+1}^{255} a_j b_{256+i-j}.
$$

A coefficient that would land at degree 256 wraps with a minus sign.
[Shift.lean](../MlKem/Shift.lean) proves this formula for repeated multiplication
by $X$ before relating it to evaluation.

## 2. Identify every coordinate

Write $\gamma_i=17^{2\,\mathrm{rev}_7(i)+1}$. For $i<128$ and $d\in\{0,1\}$,
[`ntt_component`](../MlKem/Evaluation.lean) proves

$$
\operatorname{NTT}(a)_{2i+d}=\sum_{j=0}^{127}a_{2j+d}\gamma_i^j .
$$

The invariant `project h i d` evaluates the parity-$d$ coefficients in the
block of $h$ pairs containing $i$. Each layer halves $h$ and picks the child
block containing $i$. The appropriate signed twiddle is $\gamma_i^{h/2}$.
After seven steps only a single pair remains. The implementation order
follows from the proof.

[Roots.lean](../MlKem/Roots.lean) connects the bit-reversal builder to the
root powers. Small finite certificates concern only public indices and
fixed parameters. All coefficient vectors remain symbolic.

## 3. Relate multiplication to the reference

A pair $(p_0,p_1)$ denotes $p_0+p_1X$ with $X^2=\gamma_i$. Shifting once
maps it to $(\gamma_i p_1,p_0)$. Shifting twice scales by $\gamma_i$.
The identity $\gamma_i^{128}=-1$ accounts for the boundary term in the
even coordinate. Induction on the number of coefficient pairs in the
partial convolution gives [`ntt_schoolbook`](../MlKem/Product.lean).
[Transform.lean](../MlKem/Transform.lean) cancels the inverse scaling
and proves both round trips.

[Dot.lean](../MlKem/Dot.lean) keeps a single coordinate $i$ fixed while
folding over a list of pairs. Its invariant equates two residues to
coordinate $i$ of the NTT of the running coefficient sum. Each step
uses `ntt_add` and `ntt_schoolbook`. Extensionality over all 128 pairs
proves `ntt_dot` for any length. In the executable pipeline, each input
pair contributes two signed products to each i32 accumulator. The bound
of eight products permits four pairs. After finishing those accumulators
we can cancel just one inverse against `ntt_dot`. For example, four
copies of $X^{255}X$ give the constant $-4$, represented by 3325.

There are two ways to run the object-level inner product.
[`Object.dot_correct`](../MlKem/Object/Refinement.lean) uses a list of
pairs. [`Window.dot_correct`](../MlKem/Object/Window.lean) reads two byte
arrays via 64-bit pointers. Its loop proof establishes equality to the list
fold for a valid slice starting at any index, even with arbitrary unused
header words and arbitrary bytes outside the active arrays.

## 4. Justify executable words and indices

[`Rep k a x`](../MlKem/Machine/Butterfly.lean) combines a strict magnitude
bound on the signed value of word $a$ with the residue equality to $x$.
Bounds are transported through each stage, which makes ordinary and
wrapping operations distinguishable.

| Operation | Key obligation | Where to look |
|---|---|---|
| Signed high multiply | Arithmetic shift equals floor division, even for negative products | [Lane](../MlKem/Machine/Lane.lean) |
| Barrett | Exact two-shift rounding and centered result in $[-1664,1664]$ for every i16 | [Barrett](../MlKem/Machine/Barrett.lean) |
| Montgomery | The correction agrees in the low 16 bits. Both reducer forms implement the same scaled residue under their stated bounds. | [Montgomery](../MlKem/Machine/Montgomery.lean) |
| Forward | Each of seven layers adds at most one modulus of headroom, ending below $8q$ | [Machine.Transform](../MlKem/Machine/Transform.lean) |
| Packed inverse | Three doublings from 3329, center at 1665, then four doublings. The bounds 26,632 and 26,640 are both below 32,768. | [AVX2.Transform](../MlKem/AVX2/Transform.lean) |
| Accumulator | Each pair contributes two products. $8\cdot3328^2 < 3329\cdot 2^{15}$ satisfies the wide reducer precondition. | [Accumulator](../MlKem/Machine/Accumulator.lean) |

The [loop invariant](../MlKem/InPlace.lean) is independent of arithmetic.
A slot owns two addresses, and each address has exactly one owner.
After $n$ pair writes, the slots below $n$ contain the layer result.
The other slots still contain their original data. At 128, the sequential
loop equals the simultaneous layer.

The [AVX2 routing proof](../MlKem/AVX2/Routing.lean) is also generic over the
pair operation. It checks both operand addresses, the chosen output side and
the table index. This permits a lazy inverse sum in the packed backend while
keeping the same routing argument.

How do those formulas connect to the actual calls? [The register
interpreter](../MlKem/Source/Registers.lean) treats a shuffle as a function
of two registers of lane labels. Its `none` case represents zero fill.
[The program proof](../MlKem/Source/Network.lean) checks four tables of
256 origins using `crypto_table`, then replaces the generated shuffles by
their mathematical permutations. Now the two programs agree by reduction
on the first table index, block offset and operation at each stage. Each
equality returns the complete snapshot array as well as the final register
state. This lets the same proof serve the inner product and the explorer.

## 5. Explain an intermediate mismatch

The [explorer](trace/) opens with a signed difference of one modulus.
To see why this holds in general, follow the two functions that
[Compare.lean](../Compare.lean) calls to produce those snapshots.

1. [Source.Trace](../MlKem/Source/Trace.lean) runs a scan of the extracted
   portable schedule. Dropping the initial state makes snapshot $i$ the
   result of the first $i+1$ calls. The prefix lemmas relate that scan to
   the sequential machine loop. The AVX2 tracer calls the quoted SIMD pair
   operation between permutations.
2. [AVX2.Correspondence](../MlKem/AVX2/Correspondence.lean) proves that
   `layout` and `position` are mutual inverses on all 256 positions.
   They describe the moment after arithmetic, before the next shuffle.
   `forwardTrace_agree` gives **word equality** even for noncanonical
   forward inputs. An arbitrary signed input here carries no field claim.
3. On the inverse path start from a canonical load. The sequential and
   packed paths represent the same field prefix at each stage. The table
   shows strict magnitude bounds for the packed words.

| Inverse stage length | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Strict bound on absolute value | 6,658 | 13,316 | 26,632 | 3,330 | 6,660 | 13,320 | 26,640 |

The input to length 16 has magnitude below 1,665 by
`inverseMidpoint_rep`. This explains the drop. The signed difference
theorem subtracts in mathematical integers, so it does not lose a carry
through i16 wraparound. For a full vector of 3328, the first inverse sum
is 6656 on the packed path and −2 on the portable path. A
[regression test](../tests/Smoke.lean) follows this same input through
the last short stage and the midpoint.

## 6. Recheck the boundary

[Source.Refinement](../MlKem/Source/Refinement.lean) connects the generated
quotations to the word models. For example, the low half of a widened product
is proved equal to multiplication at width 16. The left coefficient of a
multiply-accumulate is read as unsigned. Its sign extension agrees with zero
extension because the loaded coefficient lies below 3329.

[tests/Audit.lean](../tests/Audit.lean) walks the imported library modules
and checks each theorem's transitive axiom dependencies. `leanchecker`
replays the library. `leanexport` sends the listed top-level results and
their dependencies to Nanoda's independent Rust kernel. The allowed axioms
are `propext`, `Quot.sound` and `Classical.choice`. See the exact export roots
in [scripts/check.sh](../scripts/check.sh).
