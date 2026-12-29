import Std

/-!
Closed integer intervals. Every inference rule is a separate kernel theorem.
The multiplication rule checks four endpoint products and works for intervals
of either sign, including those that cross zero.
-/
namespace CryptoAutomation

structure Interval (x lo hi : Int) : Prop where
  lower : lo ≤ x
  upper : x ≤ hi

namespace Interval
variable {a b l u m n : Int}

theorem bounds (h : Interval a l u) : l ≤ a ∧ a ≤ u := ⟨h.lower, h.upper⟩

theorem ofBounds (h : l ≤ a ∧ a ≤ u) : Interval a l u := ⟨h.1, h.2⟩

theorem ofAbs {k : Nat} (h : a.natAbs ≤ k) : Interval a (-(k : Int)) k :=
  ⟨by omega, by omega⟩

theorem ofAbsLt {k : Nat} (h : a.natAbs < k) :
    Interval a (1 - (k : Int)) ((k : Int) - 1) := ⟨by omega, by omega⟩

theorem point (x : Int) : Interval x x x := ⟨Int.le_refl _, Int.le_refl _⟩

theorem signed {w : Nat} (x : BitVec w) :
    Interval x.toInt (-(2 ^ (w - 1))) (2 ^ (w - 1) - 1) :=
  ⟨x.le_toInt, by have h := BitVec.toInt_lt (x := x); omega⟩

theorem unsigned {w : Nat} (x : BitVec w) :
    Interval (x.toNat : Int) 0 ((2 ^ w : Nat) - (1 : Int)) :=
  ⟨by omega, by have h := x.isLt; omega⟩

theorem fin {k : Nat} (x : Fin k) :
    Interval (x.val : Int) 0 ((k : Int) - 1) := ⟨by omega, by omega⟩

theorem add (ha : Interval a l u) (hb : Interval b m n) :
    Interval (a+b) (l+m) (u+n) :=
  ⟨Int.add_le_add ha.lower hb.lower, Int.add_le_add ha.upper hb.upper⟩

theorem sub (ha : Interval a l u) (hb : Interval b m n) :
    Interval (a-b) (l-n) (u-m) :=
  ⟨Int.sub_le_sub ha.lower hb.upper, Int.sub_le_sub ha.upper hb.lower⟩

theorem neg (ha : Interval a l u) : Interval (-a) (-u) (-l) :=
  ⟨Int.neg_le_neg ha.upper, Int.neg_le_neg ha.lower⟩

theorem ediv (ha : Interval a l u) (positive : 0 < b) :
    Interval (a/b) (l/b) (u/b) :=
  ⟨Int.ediv_le_ediv positive ha.lower, Int.ediv_le_ediv positive ha.upper⟩

theorem emod (a : Int) (positive : 0 < b) : Interval (a%b) 0 (b-1) :=
  ⟨Int.emod_nonneg _ (by omega), by have := Int.emod_lt_of_pos a positive; omega⟩

private theorem scale (ha : Interval a l u) (v : Int) :
    Interval (a*v) (min (l*v) (u*v)) (max (l*v) (u*v)) := by
  rcases Int.le_total 0 v with pos | neg
  · exact ⟨Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_right ha.lower pos),
      Int.le_trans (Int.mul_le_mul_of_nonneg_right ha.upper pos) (Int.le_max_right _ _)⟩
  · exact ⟨Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_right ha.upper neg),
      Int.le_trans (Int.mul_le_mul_of_nonpos_right ha.lower neg) (Int.le_max_left _ _)⟩

private theorem scaleLeft (v : Int) (hb : Interval b m n) :
    Interval (v*b) (min (v*m) (v*n)) (max (v*m) (v*n)) := by
  rw [Int.mul_comm v b, Int.mul_comm v m, Int.mul_comm v n]
  exact scale hb v

theorem mul (ha : Interval a l u) (hb : Interval b m n) :
    Interval (a*b)
      (min (min (l*m) (l*n)) (min (u*m) (u*n)))
      (max (max (l*m) (l*n)) (max (u*m) (u*n))) := by
  have left := scaleLeft l hb
  have right := scaleLeft u hb
  have whole := scale ha b
  constructor
  · apply Int.le_trans _ whole.lower
    exact Int.le_min.mpr ⟨Int.le_trans (Int.min_le_left _ _) left.lower,
      Int.le_trans (Int.min_le_right _ _) right.lower⟩
  · apply Int.le_trans whole.upper
    exact Int.max_le.mpr ⟨Int.le_trans left.upper (Int.le_max_left _ _),
      Int.le_trans right.upper (Int.le_max_right _ _)⟩

/-! Natural-number intermediates are tracked in the same domain. In
particular, subtraction on Nat truncates at zero even if the eventual target
is a wrapped word. The word rewrite is a separate proof. -/
section
variable {x y i j : Nat}

theorem natLt (h : x < i) : Interval (x : Int) 0 ((i : Int) - 1) :=
  ⟨by omega, by omega⟩

theorem natLe (h : x ≤ i) : Interval (x : Int) 0 (i : Int) :=
  ⟨by omega, by omega⟩

theorem natBounds (h : i ≤ x ∧ x ≤ j) : Interval (x : Int) i j :=
  ⟨by omega, by omega⟩

theorem natBoundsLt (h : i ≤ x ∧ x < j) : Interval (x : Int) i ((j : Int) - 1) :=
  ⟨by omega, by omega⟩

theorem natAdd (hx : Interval (x : Int) l u) (hy : Interval (y : Int) m n) :
    Interval ((x + y : Nat) : Int) (l+m) (u+n) := by
  rw [Int.natCast_add]
  exact add hx hy

theorem natSub (hx : Interval (x : Int) l u) (hy : Interval (y : Int) m n) :
    Interval ((x - y : Nat) : Int) (max 0 (l-n)) (max 0 (u-m)) := by
  obtain ⟨_, _⟩ := hx
  obtain ⟨_, _⟩ := hy
  constructor <;> omega

theorem natMul (hx : Interval (x : Int) l u) (hy : Interval (y : Int) m n) :
    Interval ((x * y : Nat) : Int)
      (min (min (l*m) (l*n)) (min (u*m) (u*n)))
      (max (max (l*m) (l*n)) (max (u*m) (u*n))) := by
  rw [Int.natCast_mul]
  exact mul hx hy

theorem natDiv (hx : Interval (x : Int) l u) (pos : 0 < y) :
    Interval ((x / y : Nat) : Int) (l / y) (u / y) := by
  rw [Int.natCast_ediv]
  exact ediv hx (by omega)

theorem natMod (x : Nat) (pos : 0 < y) :
    Interval ((x % y : Nat) : Int) 0 ((y : Int)-1) := natLt (Nat.mod_lt x pos)
end

end Interval
end CryptoAutomation
