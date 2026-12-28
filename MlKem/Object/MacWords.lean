import CryptoAutomation.Replay
import MlKem.Source.Refinement

/-!
A lane here is a dword. For pair loads and for VPMADDWD, its two halves
are interpreted separately. The compiled final reduction uses a logical
shift after multiplying by a constant with its low sixteen bits clear.
-/
namespace MlKem.Object.Mac
open CryptoAutomation.Symbolic Machine

abbrev lo (x : I32) : I16 := x.setWidth 16
abbrev hi (x : I32) : I16 := (x >>> 16).setWidth 16
abbrev pack (a b : I16) : I32 := b ++ a

def madd (x y : I32) : I32 := wideMul (lo x) (lo y) + wideMul (hi x) (hi y)

inductive Kind where
  | mul | add | shr | sext | maddwd | takeLow | takeHigh
  deriving Repr, DecidableEq

def algebra : Algebra Nat Kind I32 where
  literal := BitVec.ofNat 32
  apply
    | .mul => (· * ·)
    | .add => (· + ·)
    | .shr => fun x y => x >>> y.toNat
    | .sext => fun x _ => (lo x).signExtend 32
    | .maddwd => madd
    | .takeLow => fun x y => pack (lo y) (hi x)    -- VPBLENDW 0x55
    | .takeHigh => fun x y => pack (lo x) (hi y)   -- VPBLENDW 0xaa

abbrev Tree := Formula.Tree Nat Kind
abbrev Command := Write Nat Kind

theorem low_pack (a b : I16) : lo (pack a b) = a := BitVec.setWidth_append_eq_right

theorem shift_pack (a b : I16) : pack a b >>> 16 = b.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [pack, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    show ¬16+i < 16 by omega, ↓reduceIte, Nat.add_sub_cancel_left, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]

theorem high_pack (a b : I16) : hi (pack a b) = b := by
  rw [hi, shift_pack, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

theorem zero_high (a : I16) : pack a 0 = a.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp only [pack, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and]
  split
  · rfl
  next h =>
    change (0#16).getLsbD (i-16) = _
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_of_ge a i (by omega)]

/-- The high half is the same after a signed or logical shift and a cast. -/
theorem high_signed (x : I32) : hi x = hi16 x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  simp [Mac.hi, hi16, BitVec.getLsbD_sshiftRight, hi, show ¬ 32 ≤ i by omega,
    show 16+i < 32 by omega]

/-- VPMULLD by (−3327 mod 2^16) << 16 recovers a low-word product in
the high half of the dword, for arbitrary dwords including negative ones. -/
theorem scaled (x : I32) : hi (x * 4076929024) = lo x * qinv := by
  have recover (a : I32) : hi (a <<< 16) = lo a := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i h
    simp only [hi, lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_shiftLeft, show 16+i < 32 by omega, show ¬ 16+i < 16 by omega,
      Nat.add_sub_cancel_left, decide_true, decide_false, Bool.not_false, Bool.true_and]
  rw [show (4076929024 : I32) = (qinv.setWidth 32 <<< 16) by decide,
    BitVec.shiftLeft_eq_mul_twoPow, ← BitVec.mul_assoc, ← BitVec.shiftLeft_eq_mul_twoPow,
    recover, lo, BitVec.setWidth_mul _ _ (by decide),
    BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]

def adjust (x : I32) := x + madd ((x * 4076929024) >>> 16) 62207

theorem reduction (x : I32) : hi (adjust x) = reduceWide x := by
  have hp : (62207 : I32) = pack (-3329) 0 := by decide
  rw [adjust, hp, madd, low_pack, high_pack]
  change hi (x + (wideMul (hi (x * 4076929024)) (-3329) + wideMul _ 0)) = _
  rw [scaled, wideMul, wideMul, show (-3329 : I16).signExtend 32 = -(3329 : I16).signExtend 32
    by decide, show (0 : I16).signExtend 32 = 0#32 by decide, BitVec.mul_zero, BitVec.add_zero,
    BitVec.mul_neg, ← BitVec.sub_eq_add_neg, high_signed]
  rfl

def blend (x y : I32) := pack (lo (adjust x >>> 16)) (hi (adjust y))

theorem reduced_pair (x y : I32) :
    (lo (blend x y), hi (blend x y)) = Source.Product.finish x y qinv := by
  rw [blend, low_pack, high_pack]
  change (hi (adjust x), hi (adjust y)) = _
  rw [reduction, reduction]
  rfl

end MlKem.Object.Mac
