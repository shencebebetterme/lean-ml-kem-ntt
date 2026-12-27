import CryptoAutomation.Bounds

/-!
Word operations that arise in block codecs. Every statement is parametric
in the buffer width. In particular, the mask width and cast width may differ.
-/
namespace CryptoAutomation.Packing

/-- Insert a digit above an already occupied prefix. Both the arithmetic
result and the new invariant are useful in a loop induction. -/
theorem insert {w i d x : Nat} {a : BitVec w}
    (ha : a.toNat < 2 ^ i) (hx : x < 2 ^ d) (space : i + d ≤ w) :
    (a ||| (BitVec.ofNat w x <<< i)).toNat = a.toNat + 2 ^ i * x ∧
    (a ||| (BitVec.ofNat w x <<< i)).toNat < 2 ^ (i + d) := by
  have bnd : a.toNat + 2 ^ i * x < 2 ^ (i + d) := by
    rw [Nat.pow_add]
    have h := Nat.mul_le_mul_left (2 ^ i) hx
    rw [Nat.mul_succ] at h
    omega
  have cap := Nat.pow_le_pow_right (n := 2) (by decide) space
  have fit : x < 2 ^ w :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
  have shifted : x <<< i < 2 ^ w := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt shifted, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
  exact ⟨rfl, bnd⟩

/-- Logical shift, narrowing (or widening) cast, then a low mask. A missing
source bit contributes zero, so this holds even beyond the end of the word. -/
theorem slice {w t d : Nat} (hd : d ≤ t) (word : BitVec w) (offset : Nat) :
    ((word >>> offset).setWidth t &&& BitVec.ofNat t (2 ^ d - 1)).toNat =
      word.toNat / 2 ^ offset % 2 ^ d := by
  have hmask : 2 ^ d - 1 < 2 ^ t := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) hd
    have hp : 0 < 2 ^ d := Nat.pow_pos (by decide)
    omega
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmask, Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ hd), Nat.shiftRight_eq_div_pow]

theorem digit {w t d : Nat} (hd : d ≤ t) (word : BitVec w) (j : Nat) :
    ((word >>> (d * j)).setWidth t &&& BitVec.ofNat t (2 ^ d - 1)).toNat =
      word.toNat / (2 ^ d) ^ j % 2 ^ d := by
  rw [slice hd, Nat.pow_mul]

/-- Construct the mask at the destination width. The shift count must
be strictly smaller than the word width even when all bits are wanted. -/
theorem computed_mask {w d : Nat} (hd : d < w) :
    ((BitVec.ofNat w 1 <<< d) - BitVec.ofNat w 1) = BitVec.ofNat w (2^d - 1) := by
  have fit : 2^d < 2^w := Nat.pow_lt_pow_right (by decide) hd
  have pos : 0 < 2^d := Nat.pow_pos (by decide)
  have hu : 1 < 2^w := by omega
  apply BitVec.eq_of_toNat_eq
  word_exact

theorem digit_computed {w t d : Nat} (hd : d < t) (word : BitVec w) (j : Nat) :
    ((word >>> (d * j)).setWidth t &&& ((BitVec.ofNat t 1 <<< d) - BitVec.ofNat t 1)).toNat =
      word.toNat / (2 ^ d) ^ j % (2 ^ d) := by
  rw [computed_mask hd, digit (Nat.le_of_lt hd)]

/-- Read a digit back without assumptions about surrounding high bits. -/
theorem read_insert {w t i d x : Nat} {a : BitVec w}
    (ha : a.toNat < 2 ^ i) (hx : x < 2 ^ d) (space : i + d ≤ w) (hd : d ≤ t) :
    (((a ||| (BitVec.ofNat w x <<< i)) >>> i).setWidth t &&&
      BitVec.ofNat t (2 ^ d - 1)).toNat = x := by
  rw [slice hd, (insert ha hx space).1, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt hx]

end CryptoAutomation.Packing

/-- Discharge common fixed-width packing goals. Unproved capacity or
disjointness is reported as a failure, with no assumptions added. -/
macro "word_pack" : tactic =>
  `(tactic| first
    | ((with_reducible apply CryptoAutomation.Packing.read_insert) <;> first | assumption | omega)
    | ((with_reducible apply CryptoAutomation.Packing.insert) <;> first | assumption | omega)
    | ((with_reducible apply CryptoAutomation.Packing.computed_mask) <;> omega)
    | ((with_reducible apply CryptoAutomation.Packing.digit_computed) <;> omega)
    | ((with_reducible apply CryptoAutomation.Packing.digit) <;> omega)
    | ((with_reducible apply CryptoAutomation.Packing.slice) <;> omega))
