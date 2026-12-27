import MlKem.Layout

/-!
FIPS 203 bit-reversal conventions. Kernel computations below are restricted
to small, public index identities. Neither the coefficients nor the arithmetic
correctness of a butterfly are tested by enumeration.
-/
namespace MlKem
open Lean.Grind

def reverseBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => (i % 2) * 2^n + reverseBits n (i / 2)

def rev7 := reverseBits 7

def root : F := 17
def zeta (i : Nat) := root ^ rev7 i
def gamma (i : Nat) := root ^ (2 * rev7 i + 1)

def Stage.fwdIndex (s : Stage) (b : Nat) := s.blocks + b
def Stage.invIndex (s : Stage) (b : Nat) := 2 * s.blocks - 1 - b

theorem power_mul (x : F) (m n : Nat) : (x ^ m) ^ n = x ^ (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]

theorem root_half : root ^ 128 = -1 := by decide
theorem root_order : root ^ 256 = 1 := by decide

theorem root_period (n : Nat) : root ^ n = root ^ (n % 256) := by
  conv => lhs; arg 2; rw [← Nat.mod_add_div n 256]
  rw [Semiring.pow_add, ← power_mul, root_order, Semiring.one_pow, Semiring.mul_one]

theorem gamma_pow (i : Nat) : gamma i ^ 128 = -1 := by
  rw [gamma, power_mul, root_period, show (2 * rev7 i + 1) * 128 % 256 = 128 by omega,
    root_half]

/-- Bridge a bounded universal statement to a Boolean table certificate. -/
theorem check_range {n : Nat} {p : Nat → Prop} [DecidablePred p]
    (h : (List.range n).all (fun i => decide (p i)) = true) : ∀ i, i < n → p i := by
  simpa only [List.all_eq_true, List.mem_range, decide_eq_true_eq] using h

/-- Shift-and-OR definition used in module-lattice's constant builder. -/
def rustRev (x : Nat) :=
  (List.range 7).foldl (fun out i => out ||| (((x >>> i) &&& 1) <<< (6 - i))) 0

set_option maxRecDepth 4096 in
theorem bitrev_table : ∀ i, i < 128 → rustRev i = rev7 i ∧ rev7 i < 128 ∧ rev7 (rev7 i) = i := by
  apply check_range
  decide +kernel

namespace Stage

theorem table_bounds (s : Stage) : ∀ b, b < s.blocks →
    (0 < s.fwdIndex b ∧ s.fwdIndex b < 128) ∧ (0 < s.invIndex b ∧ s.invIndex b < 128) := by
  have h : 0 < s.blocks ∧ s.blocks ≤ 64 := by cases s <;> decide
  intro b hb
  unfold fwdIndex invIndex
  omega

set_option maxRecDepth 4096 in
theorem inverse_exponents (s : Stage) : ∀ b, b < s.blocks →
    rev7 (s.fwdIndex b) + rev7 (s.invIndex b) = 128 := by
  apply check_range
  cases s <;> decide +kernel

theorem inverse_twiddle (s : Stage) {b : Nat} (hb : b < s.blocks) :
    zeta (s.fwdIndex b) * zeta (s.invIndex b) = -1 := by
  rw [zeta, zeta, ← Semiring.pow_add, s.inverse_exponents b hb, root_half]

/- Child selection changes the exponent by 128, i.e. a sign. -/
set_option maxRecDepth 4096 in
theorem phase_exponents (s : Stage) : ∀ i, i < 128 →
    ((2 * rev7 i + 1) * s.half) % 256 =
      rev7 (s.fwdIndex (i / s.len)) + (if i % s.len < s.half then 0 else 128) := by
  apply check_range
  cases s <;> decide +kernel

theorem phase (s : Stage) {i : Nat} (hi : i < 128) :
    gamma i ^ s.half =
      if i % s.len < s.half then zeta (s.fwdIndex (i / s.len))
      else -zeta (s.fwdIndex (i / s.len)) := by
  rw [gamma, power_mul, root_period, s.phase_exponents i hi, Semiring.pow_add]
  split
  · simp [zeta, Semiring.mul_one]
  · rw [root_half, zeta]
    grind

end Stage
end MlKem
