import MlKem.Vectored
import Lean.Data.Json

/- This test reads only the live Linux sweep from tests/vectored.py.
It decodes the original lowercase hex separately from the certificate
renderer and runs the executable Lean checker on each recording. -/
open Lean MlKem.Vectored
namespace VectoredSweep

structure RawCall where
  offset : Nat
  count : Nat
  buffers : List String
  deriving FromJson

structure RawTrace where
  schema : String
  payload : String
  file : String
  writes : List RawCall
  reads : List RawCall
  deriving FromJson

def digit (x : Char) : Except String Nat :=
  if x.isDigit then .ok (x.toNat - '0'.toNat)
  else if 'a' ≤ x ∧ x ≤ 'f' then .ok (x.toNat - 'a'.toNat + 10)
  else .error "bad hex"

def bytes (s : String) : Except String Bytes :=
  go s.toList []
where
  go : List Char → Bytes → Except String Bytes
    | [], acc => .ok acc.reverse
    | x :: y :: xs, acc => do go xs ((16 * (← digit x) + (← digit y)) :: acc)
    | [_], _ => .error "odd-length hex"

def RawCall.read (r : RawCall) : Except String Call := do
  return ⟨r.offset, r.count, ← r.buffers.mapM bytes⟩

def decode (s : String) : Except String (Bool × Trace) := do
  let (expected, r) ← (fromJson? (← Json.parse s) : Except String (Bool × RawTrace))
  unless r.schema == "vectored-v1" do throw "unknown input"
  return (expected, ⟨← bytes r.payload, ← bytes r.file,
    ← r.writes.mapM RawCall.read, ← r.reads.mapM RawCall.read⟩)

end VectoredSweep

def main : IO Unit := do
  let h ← IO.getStdin
  let mut pos := 0
  let mut neg := 0
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let (expected, t) ← IO.ofExcept (VectoredSweep.decode line)
    let observed := check t
    unless observed == expected do
      throw <| IO.userError s!"unexpected result on recording {pos + neg}"
    if observed then pos := pos + 1 else neg := neg + 1
  IO.println s!"{pos} {neg}"
