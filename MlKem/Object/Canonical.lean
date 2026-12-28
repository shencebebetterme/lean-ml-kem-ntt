import CryptoAutomation.Access
import CryptoAutomation.Replay
import MlKem.Object.ProductData

/-!
The sign correction emitted in the pinned x86-64 build is legacy SSE2.
Slots 0..15 are XMM registers, 16..47 read the input buffer, 48..79
write the output. Slots 80..128 represent the 16-byte stack cells from
RSP−112 through RSP+656. The input, output and stack regions are disjoint.
-/
namespace MlKem.Object.Canonical
open CryptoAutomation.Symbolic Machine

inductive Kind where
  | add | band | shift
  deriving Repr, DecidableEq

def algebra : Algebra Nat Kind I16 where
  literal := BitVec.ofNat 16
  apply
    | .add => (· + ·)
    | .band => (· &&& ·)
    | .shift => fun x y => x.sshiftRight y.toNat

abbrev Command := Write Nat Kind

structure SSE where
  pp : Nat
  op : Nat
  reg : Nat
  rm : Nat
  mode : Nat
  tail : List Nat

/-- Legacy opcode map 0F. Only the observed REX.R and REX.B are accepted. -/
def parse (code : List Nat) : Option SSE := do
  guard (code.all (· < 256))
  let (pp, rest) := match code with
    | 0x66 :: bs => (0x66, bs)
    | 0xf3 :: bs => (0xf3, bs)
    | _ => (0, code)
  let (r, b, rest) := match rest with
    | 0x44 :: bs => (8, 0, bs)
    | 0x41 :: bs => (0, 8, bs)
    | _ => (0, 0, rest)
  let 0x0f :: op :: m :: tail := rest | none
  return ⟨pp, op, m/8%8+r, m%8+b, m/64, tail⟩

/-- Add the region bias before interpreting the negative stack offsets.
The 8-byte pointer at RSP−120 has no overlap with any allowed vector. -/
def memory (v : SSE) (store : Bool) : Option Nat := do
  let (first, bias, count, tail) ← match v.rm, v.tail with
    | 4, 0x24 :: ds => some (80, 112, 49, ds)
    | 6, ds => if store then none else some (16, 0, 32, ds)
    | 7, ds => if store then some (48, 0, 32, ds) else none
    | _, _ => none
  let off ← match v.mode, tail with
    | 0, [] => some bias
    | 1, [d] => if d < 128 then some (bias+d) else
        if 256 ≤ bias+d then some (bias+d-256) else none
    | 2, [a,b,0,0] => some (bias+a+256*b)
    | _, _ => none
  guard (off % 16 == 0 && off / 16 < count)
  return first + off / 16

def source (v : SSE) (data : List Nat) : Option (Nat → Lane) := do
  if v.mode == 0 && v.rm == 5 then
    guard (v.tail == [0,0,0,0] && data.length == 8)
    return fun j => .imm (data[j]?.getD 0)
  guard data.isEmpty
  if v.mode == 3 then
    guard v.tail.isEmpty
    return fun j => .atLane v.rm j
  let slot ← memory v false
  return fun j => .atLane slot j

def one (row : Raw) : Option Command := do
  let v ← parse row.code
  match v.pp, v.op with
  | 0x66, 0x6f | 0xf3, 0x6f | 0, 0x28 =>
    let src ← source v row.data
    return ⟨v.reg, fun j => .copy (src j)⟩
  | 0x66, 0x7f | 0xf3, 0x7f | 0, 0x11 =>
    guard row.data.isEmpty
    let dst ← memory v true
    return ⟨dst, fun j => .copy (.atLane v.reg j)⟩
  | 0x66, 0x71 =>
    guard (v.mode == 3 && v.reg == 4 && row.data.isEmpty)
    let [k] := v.tail | none
    return ⟨v.rm, fun j => .binary .shift (.atLane v.rm j) (.imm k)⟩
  | 0x66, 0xdb | 0x66, 0xfd =>
    let src ← source v row.data
    let op := if v.op == 0xdb then Kind.band else Kind.add
    return ⟨v.reg, fun j => .binary op (.atLane v.reg j) (src j)⟩
  | _, _ => none

def decode (rows : List Raw) : Option (List Command) := do
  -- The pointer round trip touches RCX and a stack cell outside the vectors.
  let ⟨[0x48,0x8d,0x4c,0x24,0x90],[]⟩ ::
      ⟨[0x48,0x89,0x4c,0x24,0x88],[]⟩ ::
      ⟨[0x48,0x8d,0x4c,0x24,0x88],[]⟩ :: rest := rows.drop 96 | none
  (rows.take 96 ++ rest).mapM one

def layout : Layout Nat := ⟨129, 8, fun i => 16 ≤ i && i < 48, (· < 65536)⟩

def swap (op : Kind) := op == .add || op == .band

theorem comm : Commutes algebra swap := by
  intro o h x y
  cases o with
  | add => exact BitVec.add_comm x y
  | band => exact BitVec.and_comm x y
  | shift => contradiction

def spec (i : Nat) : Formula.Tree Nat Kind :=
  let x := Term.ref (16+i/8, i%8)
  .bin .add x (.bin .band (.bin .shift x (.lit 15)) (.lit 3329))

def check (p : List Command) : Bool :=
  let state := Formula.simulate 8 p
  (List.range 256).all fun i =>
    (state.read (48+i/8) (i%8)).matchesWith swap (spec i)

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

theorem decoded : (decode Image.canonical).isSome := by decide +kernel

def program := (decode Image.canonical).get decoded

theorem scanned : layout.scan [] program = true := by decide +kernel
theorem checked : check program = true := by decide +kernel

theorem output (s : File I16) (i : Nat) (hi : i < 256) :
    run algebra s program (48+i/8) (i%8) = canonicalize (s (16+i/8) (i%8)) := by
  have h := checked
  unfold check at h
  exact Formula.output comm s (List.all_eq_true.mp h i (List.mem_range.mpr hi))

def input (x : Lanes) (scratch : File I16) : File I16 := fun r j =>
  if 16 ≤ r ∧ r < 48 ∧ j < 8 then read x ((r-16)*8+j) else scratch r j

def execute (x : Lanes) (scratch : File I16) : Lanes :=
  let state := Replay.execute 8 algebra (input x scratch) program
  Vector.ofFn fun i => state.read (48+i.val/8) (i.val%8)

theorem correct (x : Lanes) (scratch : File I16) :
    execute x scratch = x.map canonicalize := by
  apply buffer_ext
  intro i hi
  rw [execute, read_get _ hi, Vector.getElem_ofFn, Replay.read_execute, output _ _ hi, input,
    ite_eq_left (by omega), show (16+i/8-16)*8+i%8 = i by omega,
    read_get _ hi, read_get _ hi, Vector.getElem_map]

end MlKem.Object.Canonical
