import MlKem.Object.MacDecode

/-!
One certificate for each straight-line region. Keeping the accumulator
and prepared terms symbolic makes the update proof independent of the
number of outer iterations and of the input data.
-/
namespace MlKem.Object.Mac
open CryptoAutomation.Symbolic Machine

def swap (op : Kind) := op == .add || op == .mul

theorem comm : Commutes algebra swap := by
  intro o h x y
  cases o with
  | add => exact BitVec.add_comm x y
  | mul => exact BitVec.mul_comm x y
  | _ => contradiction

def cell (base i : Nat) : Tree := .ref (base+i/8, i%8)
def zeroReg (i : Nat) : Tree := .ref (0, i%8)

def update (i : Nat) : Tree × Tree :=
  let a := Term.bin .takeLow (zeroReg i) (cell 64 i)
  let b := Term.bin .shr (cell 64 i) (.lit 16)
  let factor := fun r => Term.bin .sext (cell r i) (.lit 0)
  let c0 := Term.bin .add (cell 16 i) (.bin .mul a (factor 80))
  let c1 := Term.bin .add (cell 32 i) (.bin .mul b (factor 80))
  (.bin .add c0 (.bin .mul b (factor 112)), .bin .add c1 (.bin .mul a (factor 96)))

def reduced (i : Nat) : Tree :=
  let red := fun x : Tree => Term.bin .add x
    (.bin .maddwd (.bin .shr (.bin .mul x (.lit 4076929024)) (.lit 16)) (.lit 62207))
  .bin .takeHigh (.bin .shr (red (cell 16 i)) (.lit 16)) (red (cell 32 i))

def compare (s : Replay.State Tree) (base i : Nat) (t : Tree) :=
  (s.read (base+i/8) (i%8)).matchesWith swap t

def checkRows (p : List Command) (zero : Nat → Tree) (expected : Nat → Tree × Tree) : Bool :=
  let s := Formula.simulate 8 p
  (List.range 128).all fun i =>
    (s.read 0 (i%8)).matchesWith swap (zero i) &&
    compare s 16 i (expected i).1 && compare s 32 i (expected i).2

def checkFinish (p : List Command) : Bool :=
  let s := Formula.simulate 8 p
  (List.range 128).all fun i => compare s 48 i (reduced i)

def checkInit (p : List Command) :=
  checkRows p (fun _ => .lit 0) (fun _ => (.lit 0, .lit 0))

def checkStep (p : List Command) := checkRows p zeroReg update

def acc (s : File I32) (i : Nat) : I32 × I32 :=
  (s (16+i/8) (i%8), s (32+i/8) (i%8))

theorem rows_eq {p : List Command} {zero : Nat → Tree} {expected : Nat → Tree × Tree}
    (checked : checkRows p zero expected = true) (s : File I32) {i : Nat} (hi : i < 128) :
    run algebra s p 0 (i%8) = Formula.value algebra s (zero i) ∧
    acc (run algebra s p) i =
      Prod.map (Formula.value algebra s) (Formula.value algebra s) (expected i) := by
  unfold checkRows at checked
  have h := List.all_eq_true.mp checked _ (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, compare] at h
  exact ⟨Formula.output comm s h.1.1,
    Prod.ext (Formula.output comm s h.1.2) (Formula.output comm s h.2)⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option Elab.async false

theorem decoded : (decode Image.accumulate).isSome := by decide +kernel
def program := (decode Image.accumulate).get decoded

theorem scanned : safe program = true := by decide +kernel
theorem initialized : checkInit program.init = true := by decide +kernel
theorem updated : checkStep program.step = true := by decide +kernel
theorem finished : checkFinish program.finish = true := by decide +kernel

theorem output (s : File I32) (i : Nat) (hi : i < 128) :
    run algebra s program.finish (48+i/8) (i%8) = blend (acc s i).1 (acc s i).2 := by
  have h := finished
  unfold checkFinish at h
  have row := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold compare at row
  exact Formula.output comm s row

end MlKem.Object.Mac
