import CryptoAutomation.Access
import MlKem.Object.Certificate

/-!
A separate read-before-write check. Functional independence of the
initial scratch data would still allow dead reads. Check every decoded
write in program order, including writes that later get overwritten.
-/
namespace MlKem.Object.Access
open CryptoAutomation.Symbolic

def initialSlot (inv : Bool) (slot : Nat) : Bool :=
  base inv ≤ slot && slot < base inv + 16

def layout (inv : Bool) : Layout Nat :=
  ⟨16 + frame inv / 32, 16, initialSlot inv, (· < 65536)⟩

abbrev readable (inv : Bool) (earlier : List Instr) := (layout inv).readable earlier
abbrev scan (inv : Bool) (seen : List Instr) := (layout inv).scan seen

theorem read_origin {inv : Bool} {pfx : List Instr} {slot j : Nat}
    (h : readable inv pfx.reverse (.atLane slot j) = true) :
    j < 16 ∧ slot < 16 + frame inv / 32 ∧
    ((base inv ≤ slot ∧ slot < base inv + 16) ∨ ∃ w ∈ pfx, w.dst = slot) := by
  simpa only [layout, initialSlot, Bool.and_eq_true, decide_eq_true_eq] using
    (layout inv).origin h

set_option maxHeartbeats 25000000
set_option maxRecDepth 16384
set_option Elab.async false

theorem scanned (inv : Bool) : scan inv [] (program inv) = true := by
  cases inv <;> decide +kernel

/-- A prefix cannot read a register or spill before the first write.
The two-source case checks both reads before adding the destination. -/
theorem safe_at (inv : Bool) (pfx : List Instr) (w : Instr) (rest : List Instr)
    (h : program inv = pfx ++ w :: rest) :
    w.dst < 16 + frame inv / 32 ∧ ∀ j, j < 16 →
      match w.lane j with
      | .copy x => readable inv pfx.reverse x = true
      | .binary _ x y => readable inv pfx.reverse x = true ∧ readable inv pfx.reverse y = true := by
  have result := scanned inv
  rw [h] at result
  have ok := (layout inv).scan_at pfx [] w rest result
  rw [List.append_nil] at ok
  have info := (layout inv).unpack ok
  refine ⟨info.1, fun j hj => ?_⟩
  have row := info.2 j hj
  cases he : w.lane j <;> simpa only [he] using row

end MlKem.Object.Access
