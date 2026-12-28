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

def available (inv : Bool) (earlier : List Instr) (slot : Nat) : Bool :=
  initialSlot inv slot || earlier.any fun w => w.dst == slot

def readable (inv : Bool) (earlier : List Instr) : Lane → Bool
  | .imm v => v < 65536
  | .atLane slot j => j < 16 && slot < 16 + frame inv / 32 && available inv earlier slot

def safe (inv : Bool) (earlier : List Instr) (w : Instr) : Bool :=
  w.dst < 16 + frame inv / 32 && (List.range 16).all fun j =>
    match w.lane j with
    | .copy x => readable inv earlier x
    | .binary _ x y => readable inv earlier x && readable inv earlier y

-- Accumulate in reverse order so the last producer is cheap to find.
def scan (inv : Bool) (earlier : List Instr) : List Instr → Bool
  | [] => true
  | w :: ws => safe inv earlier w && scan inv (w :: earlier) ws

theorem scan_at (inv : Bool) (pfx seen : List Instr) (w : Instr) (rest : List Instr)
    (h : scan inv seen (pfx ++ w :: rest) = true) :
    safe inv (pfx.reverse ++ seen) w = true := by
  induction pfx generalizing seen with
  | nil =>
    rw [List.nil_append, scan, Bool.and_eq_true] at h
    exact h.1
  | cons x xs ih =>
    rw [List.cons_append, scan, Bool.and_eq_true] at h
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (x :: seen) h.2

theorem read_origin {inv : Bool} {pfx : List Instr} {slot j : Nat}
    (h : readable inv pfx.reverse (.atLane slot j) = true) :
    j < 16 ∧ slot < 16 + frame inv / 32 ∧
    ((base inv ≤ slot ∧ slot < base inv + 16) ∨ ∃ w ∈ pfx, w.dst = slot) := by
  simpa only [readable, available, initialSlot, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_reverse, beq_iff_eq, and_assoc] using h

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
  have ok := scan_at inv pfx [] w rest result
  rw [List.append_nil, safe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1, ?_⟩
  intro j hj
  have row := ok.2 j (List.mem_range.mpr hj)
  cases he : w.lane j <;> simpa only [he, Bool.and_eq_true] using row

end MlKem.Object.Access
