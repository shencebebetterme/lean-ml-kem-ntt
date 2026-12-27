import MlKem.Machine.Montgomery
import MlKem.Roots

/-! Link signed Montgomery table entries to the bit-reversed FIPS factors. -/
namespace MlKem.Machine
open Lean.Grind
open scoped Fin.IntCast Fin.NatCast

def center (x : F) : I16 :=
  if x.val > 1664 then liftF x - 3329 else liftF x

theorem center_exact (x : F) :
    (center x).toInt = if x.val > 1664 then (x.val : Int) - 3329 else (x.val : Int) := by
  unfold center
  split
  · rw [BitVec.toInt_sub, toInt_lift, show (3329 : I16).toInt = 3329 by decide, bmod16 (by omega)]
  · rw [toInt_lift]

theorem center_range (x : F) : (center x).toInt.natAbs ≤ 1664 := by
  rw [center_exact]
  split <;> omega

theorem center_residue (x : F) : residue (center x) = x := by
  have h : residue (center x) = residue (liftF x) := by
    rw [residue, residue, center_exact, toInt_lift, IsCharP.intCast_ext_iff 3329]
    split <;> omega
  exact h.trans (residue_lift x)

/-- Montgomery encoding of one public constant. -/
def mont (z : F) := center (z * 65536)

def mulConst (a : I16) (z : F) : I16 := fqmul a (mont z)

theorem mulConst_range (a : I16) (z : F) : (mulConst a z).toInt.natAbs < 3329 := by
  have h : (mont z).toInt.natAbs ≤ 1664 := center_range _
  rw [mulConst, fqmul_exact _ _ h]
  exact red_range (product_admissible a _ h)

theorem cancel_R {a b : F} (h : 65536 * a = 65536 * b) : a = b := by
  have t := congrArg (fun x : F => 169 * x) h
  grind

theorem mulConst_residue (a : I16) (z : F) :
    residue (mulConst a z) = residue a * z := by
  apply cancel_R
  have h : (mont z).toInt.natAbs ≤ 1664 := center_range _
  rw [residue, mulConst, fqmul_exact _ _ h, red_residue, Ring.intCast_mul]
  change residue a * residue (center (z * 65536)) = _
  rw [center_residue]
  grind

/-- Repeated modular multiplication in the table generator. -/
def powerTable : Nat → F
  | 0 => 1
  | i+1 => powerTable i * 17

theorem powerTable_correct (i : Nat) : powerTable i = root ^ i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [powerTable, ih, Fin.pow_succ]; rfl

def factor (i : Nat) := powerTable (rustRev i)
def baseFactor (i : Nat) := factor i * factor i * 17
def invScale : F := (1665 : F) ^ 7

theorem factor_correct {i : Nat} (hi : i < 128) : factor i = zeta i := by
  rw [factor, powerTable_correct, (bitrev_table i hi).1, zeta]

theorem baseFactor_correct {i : Nat} (hi : i < 128) : baseFactor i = gamma i := by
  rw [baseFactor, factor_correct hi, zeta, gamma, Fin.pow_succ, Nat.two_mul,
    Semiring.pow_add]
  rfl

theorem scale_checked : invScale = 3303 ∧ mont invScale = 512 ∧ mont 65536 = 1353 := by
  decide

end MlKem.Machine
