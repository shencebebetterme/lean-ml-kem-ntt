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

## One executable proof through all three memory views

[Client.publicBytes_correct](../MlKem/Object/Client.lean) makes the local
contracts part of the executable path. It first runs `2k` [transform calls](calls.md)
on the vectors. Each row then starts from a byte-addressed iterator
with a chosen starting index. The last step reads all the rows and the
suffix out of the struct described below. Every step has an explicit
failure result. The theorem proves success and the exact output bytes.

```lean
theorem publicBytes_correct (c : Context) (x : Inputs k) (v : Valid c k)
    (hk : 2 ≤ k) (h : k ≤ 4) :
    (publicBytes c x).map (List.map BitVec.toNat) = some (spec x)
```

`Valid` requires a valid forward call site and valid paired slices of
length `k`. The proof permits arbitrary initial scratch, padding and
addresses satisfying those conditions. The three memory views are
independent. Lean supplies the transfers from each call to the iterator
and from the completed rows into the struct. The ACVP run uses
`fixture_valid` with unaligned buffers, nonzero scratch and index 3.

## Inside the linked client

This section describes the default Rust 1.94.0 build. The
[compiler migration](migration.md) follows the same client to the
vectorized Rust 1.95.0 loops and proves that the two encoders agree on
every input image.

The client calls RustCrypto's public API. Its release executable contains
three specializations of `EncryptionKey::to_bytes`. The compiler emits one
loop per row, followed later by two loads and stores of the suffix.
[EncoderCode.lean](../MlKem/Object/EncoderCode.lean) describes both observed
register allocations, the initial address computation, alignment instructions,
shifts, stores, loop counter and conditional branch. The Lean decoder accepts
a plan only when the reconstructed instructions match the entire interval.

| Rank | Function size | Start of each row interval | Suffix copy | Row data offset | ρ offset |
|---|---:|---|---|---:|---:|
| 2 | 495 | `0x2c`, `0xfa` | `0x1bf` | 2,048 | 3,072 |
| 3 | 671 | `0x2c`, `0xea`, `0x1b3` | `0x26f` | 0 | 6,144 |
| 4 | 879 | `0x2c`, `0xfa`, `0x1c3`, `0x283` | `0x33f` | 8,192 | 10,240 |

Code offsets are relative to the start of each function. The last two
columns are data offsets from R14 in the pinned build. Each row is 512
bytes. The nonuniform placement matters, especially at rank 3. These
observations do not define a Rust ABI.

[The execution proof](../MlKem/Object/Encoder.lean) accounts for an
optimization. A pair of zero-extended 16-bit words becomes a 16-bit store
of the low part of `(y << 12) | x` and a byte store of `y >> 4`. The upper
byte does not depend on x. `packet_eq` proves equality to the u128 model
even for arbitrary 16-bit words. `loop_eq` then follows all 64 iterations,
each consuming eight bytes and producing six. A loop that runs out of
fuel returns `none`. The theorem proves success and exact output.

[Key.lean](../MlKem/Object/Key.lean) places the computed rows and ρ at
the observed offsets with arbitrary bytes elsewhere, proves every word
read, and combines the loops and suffix copy.

```lean
theorem publicBytes_correct (x : Inputs k) (rest : Region) (hk : 2 ≤ k) (h : k ≤ 4) :
    (publicBytes x rest).map (List.map BitVec.toNat) = some (spec x)
```

[The reader](../audit/src/linked.rs) finds the three monomorphizations
by symbol and size. It decodes from each function's first instruction
and compares the selected rows to [Lean's export](../tests/Rows.lean).
For each RIP-relative data reference, it reads the bytes at the target in
the file-backed read-only load segment. Only the four displacement bytes
are normalized before comparing to the archive model. The resolved
constant words must match exactly.

| Intervals in the linked executable | Bytes | Static instructions |
|---|---:|---:|
| Five arithmetic intervals shared with the [archive](object.md) | 6,248 | 1,020 |
| Nine row loops, including LEA and padding | 815 | 197 |
| Three suffix copies | 90 | 12 |
| [Forward and sign entry and exit code](calls.md) | 102 | 28 |
| Total | **7,255** | **1,257** |

The reader checks 15 conditional branch destinations, three indirect call
targets, 47 PC-relative data references and 1,337 referenced 16-bit
words. CI checks the executable's digest again after running the public
comparisons. These counts are static.
A match does not establish that runtime dispatch chose a particular backend.

```sh
python3 tests/linked.py             # build and inspect the linked release client
lake build MlKem.Object.Key
lake env lean --run tests/Encoder.lean
```

[Nine ELF controls](../tests/linked.py) include redirecting a broadcast
to a second legal constant, switching the first call target, shortening
a copy, changing a row base, moving a suffix load and changing the final
back edge. The temporary files are never executed.
[Lean controls](../tests/Encoder.lean) distinguish a malformed back edge
from a wrong shift that changes just the last byte of each group of six.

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
   The full check runs it under both pinned toolchains.
2. Python independently derives $\rho,\sigma$ with SHA3-512, samples the
   matrix with SHAKE128 in column-then-row byte order and samples $s,e$
   with SHAKE256 and the two centered binomial parameters.
3. [Lean](../Keys.lean) checks all lengths and ranges. It executes each
   row both as a list and at byte addresses starting at index 3.
   It emits the composed client's bytes after comparing the scalar and
   vector packing models, the arithmetic path and the slower coefficient
   specification.
4. The harness compares each Rust build and the Lean output to the published `ek`.
   Missing, repeated or reordered records fail. A mismatch reports the case
   and byte, including the row and coefficient pair when applicable.

```sh
python3 scripts/keys.py          # IDs 1, 26, 51 from the repository
python3 scripts/keys.py --all    # exact snapshot, cached under .build/acvp
python3 scripts/keys.py --both --all  # both compilers, same 75 cases
python3 tests/key_controls.py    # run after any command above
```

[The controls](../tests/key_controls.py) change only test inputs. On
case 1, transposing the matrix changes 765 bytes, setting the error vector
to zero changes 764 and flipping a bit of the supplied suffix changes
only byte 799. The harness also rejects truncated arrays and values just
above each allowed range.

## Limits

The proof starts after sampling. It assumes the instruction semantics,
ELF correspondence and the caller's populated input struct. The packing
loops use nonnegative offsets within disjoint, accessible buffers,
with the output index zero at entry. The u128 model is handwritten and
serves as a proved intermediate specification. The compiled client glue,
copies outside the [transform contract](calls.md), loader behavior and
backend selection remain outside the proof. The tests cover hashing
and sampling through the public result and ignore `dk`. The work makes no certification, full KeyGen,
timing or protocol security claim. Use only published test vectors here.
