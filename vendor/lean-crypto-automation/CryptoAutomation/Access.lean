import CryptoAutomation.Symbolic

/-!
Check every operand of a straight-line program before making its
destination available. This includes reads in dead writes and reads of a
destination that aliases one or both sources. All slots have equal width.
-/
namespace CryptoAutomation.Symbolic

variable {Lit Op α : Type}

structure Layout (Lit : Type) where
  slots : Nat
  width : Nat
  input : Nat → Bool
  literal : Lit → Bool

namespace Layout

variable (l : Layout Lit)

/-- `seen` is a reversed prefix. An input slot or any earlier definition
initializes all physical lanes of a slot. -/
def available (seen : List (Write Lit Op)) (i : Nat) : Bool :=
  l.input i || seen.any fun w => w.dst == i

def readable (seen : List (Write Lit Op)) : Arg Lit → Bool
  | .imm v => l.literal v
  | .atLane i j => j < l.width && i < l.slots && l.available seen i

def safe (seen : List (Write Lit Op)) (w : Write Lit Op) : Bool :=
  w.dst < l.slots && (List.range l.width).all fun j =>
    match w.lane j with
    | .copy x => l.readable seen x
    | .binary _ x y => l.readable seen x && l.readable seen y

def scan (seen : List (Write Lit Op)) : List (Write Lit Op) → Bool
  | [] => true
  | w :: ws => l.safe seen w && scan (w :: seen) ws

theorem scan_at (pfx seen : List (Write Lit Op)) (w : Write Lit Op)
    (rest : List (Write Lit Op)) (h : l.scan seen (pfx ++ w :: rest) = true) :
    l.safe (pfx.reverse ++ seen) w = true := by
  induction pfx generalizing seen with
  | nil =>
    rw [List.nil_append, scan, Bool.and_eq_true] at h
    exact h.1
  | cons x xs ih =>
    rw [List.cons_append, scan, Bool.and_eq_true] at h
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using
      ih (x :: seen) h.2

theorem origin {pfx : List (Write Lit Op)} {i j : Nat}
    (h : l.readable pfx.reverse (.atLane i j) = true) :
    j < l.width ∧ i < l.slots ∧ (l.input i = true ∨ ∃ w ∈ pfx, w.dst = i) := by
  simpa only [readable, available, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, List.mem_reverse, beq_iff_eq, and_assoc] using h

theorem unpack {seen : List (Write Lit Op)} {w : Write Lit Op}
    (ok : l.safe seen w = true) :
    w.dst < l.slots ∧ ∀ j, j < l.width →
      match w.lane j with
      | .copy x => l.readable seen x = true
      | .binary _ x y => l.readable seen x = true ∧ l.readable seen y = true := by
  rw [safe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  refine ⟨ok.1, ?_⟩
  intro j hj
  have row := ok.2 j (List.mem_range.mpr hj)
  cases he : w.lane j <;> simpa only [he, Bool.and_eq_true] using row

/-- A pair of files agrees on the initialized part of the physical layout. -/
def Agree (seen : List (Write Lit Op)) (s t : File α) : Prop :=
  ∀ i j, l.readable seen (.atLane i j) = true → s i j = t i j

variable {l} {s t : File α} {seen : List (Write Lit Op)}

theorem Agree.arg (rel : l.Agree seen s t) (a : Algebra Lit Op α) {x : Arg Lit}
    (h : l.readable seen x = true) : x.read a s = x.read a t := by
  cases x with
  | imm => rfl
  | atLane i j => exact rel i j h

theorem Agree.write (rel : l.Agree seen s t) (a : Algebra Lit Op α)
    {w : Write Lit Op} (h : l.safe seen w = true) :
    l.Agree (w :: seen) (step a s w) (step a t w) := by
  intro i j hij
  simp only [readable, available, List.any_cons, Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hij
  simp only [step, beq_iff_eq]
  split
  · have row := (l.unpack h).2 j hij.1.1
    cases he : w.lane j with
    | copy x =>
      rw [he] at row
      exact rel.arg a row
    | binary o x y =>
      rw [he] at row
      rw [Expr.eval, Expr.eval, rel.arg a (x := x) row.1, rel.arg a (x := y) row.2]
  · apply rel
    simp only [readable, available, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq]
    grind

theorem Agree.run (rel : l.Agree seen s t) (a : Algebra Lit Op α)
    {p : List (Write Lit Op)} (h : l.scan seen p = true) :
    l.Agree (p.reverse ++ seen) (Symbolic.run a s p) (Symbolic.run a t p) := by
  induction p generalizing seen s t with
  | nil => exact rel
  | cons w ws ih =>
    rw [scan, Bool.and_eq_true] at h
    rw [List.reverse_cons, List.append_assoc]
    exact ih (rel.write a h.1) h.2

/-- On any written physical lane, changing the initial scratch file
cannot affect the result. No assumptions on the operations are needed. -/
theorem scratch_irrelevant (a : Algebra Lit Op α) {p : List (Write Lit Op)}
    (checked : l.scan [] p = true)
    (inputs : ∀ i j, i < l.slots → j < l.width → l.input i = true → s i j = t i j)
    {w : Write Lit Op} (hw : w ∈ p) {j : Nat} (hj : j < l.width) :
    Symbolic.run a s p w.dst j = Symbolic.run a t p w.dst j := by
  have initial : l.Agree (Op := Op) [] s t := by
    intro i k h
    simp only [readable, available, Bool.and_eq_true, List.any_nil,
      Bool.or_false, decide_eq_true_eq] at h
    exact inputs i k h.1.2 h.1.1 h.2
  obtain ⟨pre, post, he⟩ := List.append_of_mem hw
  have ok := checked
  rw [he] at ok
  have bounds := (l.unpack (l.scan_at pre [] w post ok)).1
  apply initial.run a checked
  simp only [readable, hj, bounds, available, List.append_nil, List.any_eq_true,
    List.mem_reverse, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨trivial, trivial⟩, Or.inr ⟨w, hw, rfl⟩⟩

end Layout
end CryptoAutomation.Symbolic
