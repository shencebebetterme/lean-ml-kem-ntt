import MlKem.Layout

/-! Signed Rust lane primitives as bit-vectors. Arithmetic right shifts use
Euclidean division by a positive power of two, including on negative inputs. -/
namespace MlKem.Machine
open Lean.Grind
open scoped Fin.NatCast Fin.IntCast

abbrev I16 := BitVec 16
abbrev I32 := BitVec 32
abbrev Lanes := Buffer I16

def liftF (x : F) : I16 := BitVec.ofNat 16 x.val
def residue (x : I16) : F := (x.toInt : F)

abbrev Fits16 (x : Int) := -32768 ≤ x ∧ x < 32768
abbrev Fits32 (x : Int) := -2147483648 ≤ x ∧ x < 2147483648

theorem signed_range (x : I16) : Fits16 x.toInt :=
  ⟨x.le_toInt, BitVec.toInt_lt⟩

theorem bmod16 {x : Int} (h : Fits16 x) : x.bmod (2 ^ 16) = x :=
  Int.bmod_eq_of_le h.1 h.2

theorem bmod32 {x : Int} (h : Fits32 x) : x.bmod (2 ^ 32) = x :=
  Int.bmod_eq_of_le h.1 h.2

theorem toInt_lift (x : F) : (liftF x).toInt = x.val := by
  unfold liftF
  have small : x.val < 2^16 := by omega
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

@[simp] theorem residue_lift (x : F) : residue (liftF x) = x := by
  rw [residue, toInt_lift, Ring.intCast_natCast]
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

theorem lift_cast {x : Int} (h : 0 ≤ x ∧ x < 3329) : (liftF (x : F)).toInt = x := by
  rw [toInt_lift, ← Int.toNat_of_nonneg h.1, Ring.intCast_natCast]
  change ((x.toNat % 3329 : Nat) : Int) = x.toNat
  rw [Nat.mod_eq_of_lt (by omega)]

theorem mul_bounds {x y : Int} {a b : Nat} (hx : x.natAbs ≤ a) (hy : y.natAbs ≤ b) :
    (x * y).natAbs ≤ a * b := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

def wideMul (x y : I16) : I32 := x.signExtend 32 * y.signExtend 32

theorem wideMul_exact (x y : I16) : (wideMul x y).toInt = x.toInt * y.toInt := by
  rw [wideMul, BitVec.toInt_mul, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide)]
  have hx := signed_range x
  have hy := signed_range y
  have := mul_bounds (x := x.toInt) (y := y.toInt) (a := 32768) (b := 32768)
    (by omega) (by omega)
  apply bmod32
  omega

def hi16 (x : I32) : I16 := (x.sshiftRight 16).setWidth 16
def mulHi (x y : I16) := hi16 (wideMul x y)

/-- A narrowing cast on a shifted signed word. -/
theorem hi16_exact (x : I32) : (hi16 x).toInt = x.toInt / 65536 := by
  rw [hi16, ← BitVec.signExtend_eq_setWidth_of_le _ (by decide),
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide), BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow]
  have h : Fits32 x.toInt := ⟨x.le_toInt, BitVec.toInt_lt⟩
  exact bmod16 (by omega)

theorem mulHi_exact (x y : I16) : (mulHi x y).toInt = x.toInt * y.toInt / 65536 := by
  rw [mulHi, hi16_exact, wideMul_exact]

def canonicalize (x : I16) : I16 := x + (x.sshiftRight 15 &&& 3329)

theorem mask (x : I16) :
    x.sshiftRight 15 &&& 3329 = if x.toInt < 0 then 3329 else 0 := by
  have h := signed_range x
  split
  next =>
    have hm : x.sshiftRight 15 = BitVec.allOnes 16 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_allOnes,
        ite_eq_left (by decide)]
      omega
    rw [hm, BitVec.allOnes_and]
  next =>
    have hm : x.sshiftRight 15 = 0 := by
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, show (0 : I16).toInt = 0 by decide]
      omega
    rw [hm]; decide

/-- The result is the unique canonical lane, a stronger postcondition than
equality of residues. -/
theorem canonicalize_exact (x : I16) (h : -3329 ≤ x.toInt ∧ x.toInt < 3329) :
    canonicalize x = liftF (residue x) := by
  apply BitVec.eq_of_toInt_eq
  rw [canonicalize, mask, BitVec.toInt_add, residue]
  split
  next hx =>
    have e : (x.toInt : F) = ((x.toInt + 3329 : Int) : F) := by
      rw [IsCharP.intCast_ext_iff 3329]
      omega
    rw [show (3329 : I16).toInt = 3329 by decide, bmod16 (by omega), e, lift_cast (by omega)]
  next hx =>
    rw [show (0 : I16).toInt = 0 by decide, Int.add_zero, bmod16 (signed_range _), lift_cast (by omega)]

end MlKem.Machine
