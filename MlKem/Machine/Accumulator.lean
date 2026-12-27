import MlKem.Machine.Butterfly

/-! An i32 sum counts individual products. One quadratic component contributes
two products per vector element, so the largest supported sum contains eight. -/

namespace MlKem.Machine
open Lean.Grind
open scoped Fin.IntCast

abbrev AccBound (n : Nat) := n * (3328 * 3328)

def Acc (n : Nat) (v : I32) (x : F) : Prop :=
  v.toInt.natAbs ≤ AccBound n ∧ (v.toInt : F) = 65536 * x

theorem acc_zero : Acc 0 0 0 := by
  unfold Acc
  decide

theorem acc_one {a b : I16} {x y : F} (ha : Rep 3329 a x) (hb : Rep 3329 b (y * 65536)) :
    Acc 1 (wideMul a b) (x * y) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, he⟩ := hb
  unfold Acc
  rw [wideMul_exact]
  constructor
  · exact mul_bounds (a := 3328) (b := 3328) (by omega) (by omega)
  · rw [Ring.intCast_mul]
    unfold residue at *
    grind

theorem acc_add_fits {m n : Nat} {u v : I32} {x y : F}
    (hu : Acc m u x) (hv : Acc n v y) (count : m + n ≤ 8) :
    Fits32 (u.toInt + v.toInt) ∧ (u.toInt + v.toInt).natAbs ≤ AccBound (m+n) := by
  have := hu.1
  have := hv.1
  unfold AccBound at *
  omega

theorem acc_add {m n : Nat} {u v : I32} {x y : F}
    (hu : Acc m u x) (hv : Acc n v y) (count : m + n ≤ 8) :
    Acc (m+n) (u+v) (x+y) := by
  obtain ⟨hs, hb⟩ := acc_add_fits hu hv count
  unfold Acc
  rw [BitVec.toInt_add, bmod32 hs, Ring.intCast_add, hu.2, hv.2]
  exact ⟨hb, (Semiring.left_distrib _ _ _).symm⟩

/-- Discharge the precondition of the wide Montgomery reduction. -/
theorem acc_admissible {n : Nat} {a : I32} {x : F} (h : Acc n a x) (hn : n ≤ 8) :
    Admissible a.toInt := by
  have := h.1
  unfold AccBound at *
  omega

def finish (a : I32) := canonicalize (reduceWide a)

theorem finish_correct {n : Nat} {a : I32} {x : F} (h : Acc n a x) (hn : n ≤ 8) :
    finish a = liftF x := by
  have ha := acc_admissible h hn
  have he := reduceWide_exact a ha
  have hr := red_range ha
  have eq : residue (reduceWide a) = x := by
    apply cancel_R
    rw [residue, he, red_residue, h.2]
  rw [finish, canonicalize_exact _ (by omega), eq]

end MlKem.Machine
