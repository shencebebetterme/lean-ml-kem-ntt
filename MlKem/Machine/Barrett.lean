import MlKem.Machine.Lane

/-! The portable ml-kem Barrett reducer, with its two shifts kept distinct. -/
namespace MlKem.Machine
open Lean.Grind
open scoped Fin.IntCast

def quotient (a : I16) : I16 := (mulHi a 20159 + 512).sshiftRight 10
def barrett (a : I16) : I16 := a - quotient a * 3329

theorem reciprocal : ((2^26 + 3329 / 2) / 3329 : Nat) = 20159 := by decide

theorem biased_high_fits (a : I16) : Fits16 ((mulHi a 20159).toInt + 512) := by
  rw [mulHi_exact, show (20159 : I16).toInt = 20159 by decide]
  have := signed_range a
  omega

theorem quotient_exact (a : I16) :
    (quotient a).toInt = (a.toInt * 20159 / 65536 + 512) / 1024 := by
  rw [quotient, BitVec.toInt_sshiftRight, BitVec.toInt_add, Int.shiftRight_eq_div_pow,
    show (512 : I16).toInt = 512 by decide, bmod16 (biased_high_fits a), mulHi_exact,
    show (20159 : I16).toInt = 20159 by decide]
  rfl

theorem centered_bound (a : I16) :
    -1664 ≤ a.toInt - (quotient a).toInt * 3329 ∧
    a.toInt - (quotient a).toInt * 3329 ≤ 1664 := by
  rw [quotient_exact]
  have := signed_range a
  omega

theorem barrett_exact (a : I16) :
    (barrett a).toInt = a.toInt - (quotient a).toInt * 3329 := by
  rw [barrett, BitVec.toInt_sub, BitVec.toInt_mul, Int.sub_bmod_bmod,
    show (3329 : I16).toInt = 3329 by decide]
  have := centered_bound a
  exact bmod16 (by omega)

theorem barrett_range (a : I16) : (barrett a).toInt.natAbs ≤ 1664 := by
  rw [barrett_exact]
  have := centered_bound a
  omega

theorem barrett_residue (a : I16) : residue (barrett a) = residue a := by
  rw [residue, residue, barrett_exact, IsCharP.intCast_ext_iff 3329]
  omega

theorem reduce_canonical (a : I16) : canonicalize (barrett a) = liftF (residue a) := by
  have := barrett_range a
  rw [canonicalize_exact _ (by omega), barrett_residue]

end MlKem.Machine
