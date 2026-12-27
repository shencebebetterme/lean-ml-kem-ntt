import MlKem.Evaluation

/-! Multiplication by X in the coefficient representation. The top coefficient
wraps with a minus sign since X^256 = -1. This proof uses no inverse transform. -/
namespace MlKem
open Lean.Grind

def shift (x : Poly) : Poly :=
  Vector.ofFn fun i => if i.val = 0 then -read x 255 else read x (i.val - 1)

def rotate (x : Poly) : Nat → Poly
  | 0 => x
  | n + 1 => shift (rotate x n)

def rotatedCoeff (x : Poly) (j i : Nat) :=
  if j ≤ i then read x (i - j) else -read x (256 + i - j)

theorem read_shift (x : Poly) {i : Nat} (hi : i < 256) :
    read (shift x) i = if i = 0 then -read x 255 else read x (i-1) := by
  rw [shift, read_get _ hi, Vector.getElem_ofFn]

theorem read_rotate (x : Poly) {j : Nat} (hj : j ≤ 256) {i : Nat} (hi : i < 256) :
    read (rotate x j) i = rotatedCoeff x j i := by
  induction j generalizing i with
  | zero => simp [rotate, rotatedCoeff]
  | succ j ih =>
    rw [rotate, read_shift _ hi]
    cases i with
    | zero =>
      rw [ite_eq_left rfl, ih (by omega) (by decide)]
      simp only [rotatedCoeff, ite_eq_left (show j ≤ 255 by omega),
        ite_eq_right (show ¬ j+1 ≤ 0 by omega)]
      rw [show 255 - j = 256 + 0 - (j+1) by omega]
    | succ i =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, ih (by omega) (by omega)]
      unfold rotatedCoeff
      rw [show 256 + i.succ - j.succ = 256 + i - j by omega]
      simp

theorem component_shift_odd (x : Poly) (i : Nat) :
    component (shift x) i 1 = component x i 0 := by
  apply eval_congr
  intro j hj
  rw [read_shift _ (by omega), ite_eq_right (by omega)]
  simp

private theorem eval_first (g : F) (f : Nat → F) (n : Nat) :
    eval g f (1 + n) = f 0 + g * eval g (fun j => f (1+j)) n := by
  rw [eval_split, Semiring.pow_one]
  simp [eval, Semiring.one_mul]

theorem component_shift_even (x : Poly) (i : Nat) :
    component (shift x) i 0 = gamma i * component x i 1 := by
  have tail : eval (gamma i) (fun j => read (shift x) (2 * (1 + j) + 0)) 127 =
      eval (gamma i) (fun j => read x (2*j+1)) 127 := by
    apply eval_congr
    intro j hj
    rw [read_shift _ (by omega), ite_eq_right (by omega)]
    congr 1
    omega
  unfold component
  rw [eval_first _ _ 127, tail, read_shift _ (by decide), ite_eq_left (by decide)]
  conv => rhs; arg 2; rw [eval]
  have h : gamma i * gamma i ^ 127 = -1 := by
    rw [CommSemiring.mul_comm, ← Semiring.pow_succ]
    exact gamma_pow _
  rw [Semiring.left_distrib, ← Semiring.mul_assoc, h]
  change -read x 255 + _ = _ + -1 * read x 255
  grind

theorem component_shift_twice (x : Poly) (i : Nat) {d : Nat} (hd : d < 2) :
    component (shift (shift x)) i d = gamma i * component x i d := by
  rcases show d = 0 ∨ d = 1 by omega with rfl | rfl
  · rw [component_shift_even, component_shift_odd]
  · rw [component_shift_odd, component_shift_even]

theorem component_rotate (x : Poly) (i n : Nat) {d : Nat} (hd : d < 2) :
    component (rotate x (2*n)) i d = gamma i ^ n * component x i d := by
  induction n with
  | zero => simp [rotate, Semiring.one_mul]
  | succ n ih =>
    rw [Nat.mul_succ, rotate, rotate, component_shift_twice _ _ hd, ih, Fin.pow_succ]
    grind

end MlKem
