# From a sampled matrix to 88,800 public bytes

[Algorithm 13 of FIPS 203](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.203.pdf#page=38)
samples its matrix directly in the transform domain. Applying a forward
transform to that matrix again would compute a different result.
[PublicKey.lean](../MlKem/PublicKey.lean) makes the two domains explicit.

## What is proved?

Fix a rank $k \leq 4$, a $k\times k$ matrix $\widehat A$ of transform
coefficients, two coefficient vectors $s,e$ and any 32 bytes $\rho$.
Each polynomial has 256 entries in $\mathbb Z/3329\mathbb Z$.

* The executable model transforms $s$ and $e$. Each row consumes
  $\widehat A_{ij}$ and $\widehat s_j$ in column order. The
  [prepared accumulator](../MlKem/Object/Mac.lean) combines their products.
  [SSE2 addition and sign correction](../MlKem/Object/Addition.lean)
  add $\widehat e_i$. All five arithmetic regions use the
  [decoded object rows](object.md).
* The reference interprets each matrix entry with mathematical INTT,
  computes [schoolbook products](../MlKem/Product.lean) with a negative
  sign on wraparound, adds $e_i$ in the coefficient domain and uses
  [direct evaluation](../MlKem/Evaluation.lean) at the prescribed roots.

$$
\widehat t_i = \operatorname{Eval}\left(
  \sum_{j=0}^{k-1} \operatorname{INTT}(\widehat A_{ij}) \cdot s_j + e_i
\right).
$$

The key step is `operands_eq`. The identity `ntt_intt` lets us interpret
any sampled matrix entry as the transform of its inverse. No hypothesis
ties $\widehat A$ to $\rho$. The bound on $k$ discharges a signed
32-bit accumulator condition. `rowAt_correct` gives the same row when
the paired iterator reads from an arbitrary [valid byte layout](../MlKem/Object/Window.lean).

[The encoder](../MlKem/Encode12.lean) packs two canonical coefficients
into a 128-bit word and takes three low bytes. Its reference uses the
arithmetic digits below. `recover` proves that splitting them at the
nibble boundary recovers the input pair.

```text
x % 256  |  x / 256 + 16 * (y % 16)  |  y / 16
```

The exported key is the row encodings in order, followed by $\rho$.

```lean
theorem key_correct (x : Inputs k) (hk : k ≤ 4) :
    (key x).map BitVec.toNat = spec x

theorem key_length (x : Inputs k) : (key x).length = 384 * k + 32
```

## What is tested?

The [NIST ACVP snapshot](https://github.com/usnistgov/ACVP-Server/tree/3adf0837732eab0f801b387692b2db2166687208/gen-val/json-files/ML-KEM-keyGen-FIPS203)
has vector set ID 42. The [runner](../scripts/keys.py) verifies both
SHA-256 digests before parsing, checks the group and case IDs, and
regenerates the [three small fixtures](../tests/keys.json) in memory.

| Parameter set | Case IDs | Public bytes per case | Rows | Public bytes |
|---|---:|---:|---:|---:|
| ML-KEM-512 | 1–25 | 800 | 50 | 20,000 |
| ML-KEM-768 | 26–50 | 1,184 | 75 | 29,600 |
| ML-KEM-1024 | 51–75 | 1,568 | 100 | 39,200 |
| Total | 75 | | 225 | 88,800 |

1. A [Rust client](../object/src/bin/public.rs) sends each published
   `d || z` seed to the locked registry API. It emits only the serialized
   encapsulation key. No probes, local patches or expected answers are provided.
2. Python independently derives $\rho,\sigma$ with SHA3-512, samples the
   matrix with SHAKE128 in column-then-row byte order and samples $s,e$
   with SHAKE256 and the two centered binomial parameters.
3. [Lean](../Keys.lean) checks all lengths and ranges. It executes each
   row both as a list and at byte addresses starting at index 3.
   It compares every public byte to its slower coefficient specification.
4. The harness compares each of the two outputs to the published `ek`.
   Missing, repeated or reordered records fail. A mismatch reports the case
   and byte, including the row and coefficient pair when applicable.

```sh
python3 scripts/keys.py          # IDs 1, 26, 51 from the repository
python3 scripts/keys.py --all    # exact snapshot, cached under .build/acvp
python3 tests/key_controls.py    # run after either command
```

[The controls](../tests/key_controls.py) change only test inputs. On
case 1, transposing the matrix changes 765 bytes, setting the error vector
to zero changes 764 and flipping a bit of the supplied suffix changes
only byte 799. The harness also rejects truncated arrays and values just
above each allowed range.

## Limits

The proof starts after sampling. Matrix assembly, calls between regions
and the u128 encoder are modeled by hand. The seed expansion, hash
functions and sampling receive interoperability coverage. The tests
ignore `dk`. The work makes no certification, full KeyGen, timing or
protocol security claim. Only published test vectors belong in these CLIs.
