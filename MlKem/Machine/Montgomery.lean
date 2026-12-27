import MlKem.Machine.Lane

/-!
Two implementations of the same Montgomery quotient. The constant multiplier
subtracts the signed high halves. The wide accumulator subtracts two i32 values
before shifting. In both cases the low lane is intentionally truncated.
-/
namespace MlKem.Machine
open Lean.Grind
open scoped Fin.IntCast

def qinv : I16 := -3327

/-- Params::<i16>::new performs five wrapping Newton iterations in u64. -/
def newton : Nat → BitVec 64
  | 0 => 3329
  | n + 1 => let w := newton n; w * (2 - 3329 * w)

theorem qinv_checked : (newton 5).setWidth 16 = qinv ∧ (3329 : I16) * qinv = 1 := by
  decide

def correction (x : Int) := (x * (-3327)).bmod 65536

def red (x : Int) := x / 65536 - correction x * 3329 / 65536

abbrev Admissible (x : Int) : Prop := x.natAbs < 3329 * 32768

theorem correction_range (x : Int) : Fits16 (correction x) :=
  ⟨Int.le_bmod (by decide : 0 < 65536), Int.bmod_lt (by decide : 0 < 65536)⟩

theorem low_agree (x : Int) : correction x * 3329 % 65536 = x % 65536 := by
  have h : correction x % 65536 = x * (-3327) % 65536 :=
    Int.bmod_emod (m := 65536)
  rw [Int.mul_emod, h, ← Int.mul_emod, Int.mul_assoc]
  omega

theorem red_identity (x : Int) : 65536 * red x = x - correction x * 3329 := by
  have := low_agree x
  unfold red
  omega

theorem red_range {x : Int} (h : Admissible x) : (red x).natAbs < 3329 := by
  have := red_identity x
  have := correction_range x
  omega

theorem red_residue (x : Int) : (65536 : F) * (red x : F) = (x : F) := by
  have eq := congrArg (fun n : Int => (n : F)) (red_identity x)
  simp only [Ring.intCast_mul, Ring.intCast_sub] at eq
  grind

def fqmul (a b : I16) : I16 :=
  mulHi a b - mulHi (a * (b * qinv)) 3329

theorem product_admissible (a b : I16) (hb : b.toInt.natAbs ≤ 1664) :
    Admissible (a.toInt * b.toInt) := by
  have := signed_range a
  have := mul_bounds (x := a.toInt) (a := 32768) (by omega) hb
  omega

theorem low_product (a b : I16) :
    (a * (b * qinv)).toInt = correction (a.toInt * b.toInt) := by
  rw [BitVec.toInt_mul, BitVec.toInt_mul, Int.mul_bmod_bmod, ← Int.mul_assoc,
    show qinv.toInt = -3327 by decide]
  rfl

theorem fqmul_fits (a b : I16) (hb : b.toInt.natAbs ≤ 1664) :
    Fits16 ((mulHi a b).toInt - (mulHi (a * (b * qinv)) 3329).toInt) := by
  rw [mulHi_exact, mulHi_exact, low_product, show (3329 : I16).toInt = 3329 by decide]
  have := red_range (product_admissible a b hb)
  unfold red at *
  omega

theorem fqmul_exact (a b : I16) (hb : b.toInt.natAbs ≤ 1664) :
    (fqmul a b).toInt = red (a.toInt * b.toInt) := by
  rw [fqmul, BitVec.toInt_sub, bmod16 (fqmul_fits a b hb), mulHi_exact, mulHi_exact,
    low_product, show (3329 : I16).toInt = 3329 by decide]
  rfl

def reduceWide (x : I32) : I16 := hi16 (x - wideMul (x.setWidth 16 * qinv) 3329)

theorem low_wide (x : I32) : (x.setWidth 16 * qinv).toInt = correction x.toInt := by
  rw [BitVec.toInt_mul, ← BitVec.signExtend_eq_setWidth_of_le _ (by decide),
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide), Int.bmod_mul_bmod,
    show qinv.toInt = -3327 by decide]
  rfl

theorem wide_sub_fits (x : I32) (h : Admissible x.toInt) :
    Fits32 (x.toInt - (wideMul (x.setWidth 16 * qinv) 3329).toInt) := by
  rw [wideMul_exact, low_wide, show (3329 : I16).toInt = 3329 by decide]
  have := correction_range x.toInt
  omega

theorem reduceWide_exact (x : I32) (h : Admissible x.toInt) :
    (reduceWide x).toInt = red x.toInt := by
  rw [reduceWide, hi16_exact, BitVec.toInt_sub, bmod32 (wide_sub_fits x h),
    wideMul_exact, low_wide, show (3329 : I16).toInt = 3329 by decide,
    ← red_identity, Int.mul_ediv_cancel_left _ (by decide)]

end MlKem.Machine
