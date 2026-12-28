# From a caller's bytes to the returned polynomial

The inverse routine copies its input to `RSP + 96`. The forward routine
uses `RSP`. Substituting the forward offset in the inverse leaves the core
instructions intact, yet the caller gets a different polynomial. Try
[the short regression test](../tests/Frame.lean).

[Frame.correct](../MlKem/Object/Frame.lean) follows the two copies and
the sign correction through a restricted model of the pinned call sites.

```lean
theorem correct {inv : Bool} (c : Caller) (u : Scratch) (v : Valid inv c.site) :
    ∃ r, run inv c u = some r ∧ Post inv c r
```

The postcondition holds for **arbitrary initial bytes**, three arbitrary
saved register values, two arbitrary arithmetic scratch files and arbitrary
released workspace. It specifies exactly which values the caller can rely on.

| Observable | On return |
|---|---|
| Destination | 256 little-endian words equal the decoded forward or inverse result |
| RBP, R14, RBX | Original bytes from the three saved slots |
| PC, RSP | Original eight-byte return address and entry RSP plus eight |
| RAX | Destination pointer |
| Memory | Every byte outside the destination and the reserved stack interval is unchanged, including the input |

[Frame.product_correct](../MlKem/Object/Frame.lean) composes two forward
invocations, the prepared arithmetic multiply and one inverse invocation.
For any two polynomials the result is `some (load (schoolbook a b))`.
Each invocation gets a fresh caller image. [Client.publicBytes_correct](../MlKem/Object/Client.lean)
uses the forward invocations in the [public key path](public-key.md).

## Where are the two copies?

Let `p` be entry RSP and `b = ((p − 24) & −32) − frame`. The three pushes
occupy the 24 bytes below `p`. The mask aligns the vector workspace.

| Direction | Frame bytes | First `memcpy` destination | Second `memcpy` source | Second destination and sign input |
|---|---:|---|---|---|
| Forward | 1,248 | `b` | `b` | `b + 736` |
| Inverse | 1,312 | `b + 96` | `b + 96` | `b + 800` |

Both sizes are 512. [FrameCode](../MlKem/Object/FrameCode.lean) reads
the frame size, offsets and counts from immediate bytes. It requires
the remaining opcodes, register choices, call tags and return sequences
to match one of the pinned templates. It also checks the balanced 680-byte
frame of `canonicalize`. [FrameMemory](../MlKem/Object/FrameMemory.lean)
implements byte stores and little-endian word reads. `compute` reads the
window selected by the decoded core, so the first copy and core offsets
can disagree in a test.

[Valid](../MlKem/Object/FrameLayout.lean) requires `p % 16 = 8`, enough
stack space and two disjoint 512-byte buffers outside `[b − 816, p + 8)`.
It bounds addresses to avoid 64-bit wraparound. The input and output may
be unaligned. The extra 816 bytes allow for the nested return slot, 680
bytes of local frame and the 128-byte red zone described in
[System V AMD64 section 3.2](https://refspecs.linuxbase.org/elf/x86_64-abi-0.99.pdf#page=17).

* `aligned_eq` checks the 64-bit AND. `geometry` proves the resulting
  alignments and bounds. `copies` proves that each transfer has separate
  input and output ranges.
* `spill` uses the [core access proof](../MlKem/Object/Access.lean) to
  bound every executed AVX2 stack destination below the saved registers.
* `save_slots` and `saved_slot` follow the three saved values and return
  address through the memory writes. `unchanged` covers all other
  addresses outside `[b − 816, p)` and the destination.

## Are the calls bound to the expected symbols?

In the archive the six indirect calls have identical instruction bytes.
[The Lean export](../tests/Rows.lean) sends a target tag separately.
[The Rust reader](../audit/src/calls.rs) checks an explicit `GOTPCREL`
relocation at the displacement field with addend −4. It distinguishes
the imported `memcpy` from the defined `canonicalize` symbol.

In the linked public client the forward transform remains. The reader
follows each RIP-relative call to its file-backed slot. It checks the
unique dynamic relocation for that slot against the imported symbol
(`GLOB_DAT`) or the exact local function address (`RELATIVE`).
The linker-patched displacement can vary. The target must still agree.

| Extra archive intervals | Bytes | Instructions | Calls |
|---|---:|---:|---:|
| Forward `[0,0x23)` and `[0x92f,0x960)` | 84 | 24 | 3 |
| Inverse `[0,0x25)` and `[0xb06,0xb39)` | 88 | 24 | 3 |
| Sign correction `[0,0xa)` and `[0x7d8,0x7e0)` | 18 | 4 | 0 |
| Total beyond [the six intervals](object.md) | **190** | **52** | **6** |

```sh
lake build MlKem.Object.Client
lake env lean --run tests/Frame.lean
python3 tests/elf.py
python3 tests/linked.py
```

The eleven Lean checks cover four valid calls, three rejected templates
and four accepted edits that change the returned words. The ELF tests
switch an otherwise valid target in each artifact. They only read the
temporary copies as data.

## Trust boundary

* The templates, register roles, vector operations and call effects have
  handwritten semantics. The model summarizes arithmetic using vector
  slots, abstracts released storage and treats `VZEROUPPER` as unobservable
  to the caller. It has no full CPU state, faults or general ABI theorem.
* The caller supplies allocated buffers and stack, the required feature
  set, input and output pointers, and correctly linked constants.
  External `memcpy` is assumed to perform the specified nonoverlapping
  copy, honor the calling convention and keep its private stack abstract.
  Neither libc implementation nor runtime symbol resolution is verified.
* Multiplication and row assembly still transfer values through Lean.
  No single machine address space or proof of runtime dispatch connects
  all of the functions. The [ELF checks](object.md) are executable
  correspondence tests outside the Lean kernel.
