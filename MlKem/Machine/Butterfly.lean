import MlKem.Machine.Barrett
import MlKem.Machine.Tables
import MlKem.Transform
import MlKem.InPlace

/-!
Simultaneous range and residue invariants. Lazy forward layers consume one
extra modulus of headroom. Inverse layers reduce the sum immediately.
-/
namespace MlKem.Machine
open Lean.Grind
open scoped Fin.IntCast

def Rep (cap : Nat) (a : I16) (x : F) := a.toInt.natAbs < cap ∧ residue a = x

def PairRep (cap : Nat) (a : I16 × I16) (x : F × F) :=
  Rep cap a.1 x.1 ∧ Rep cap a.2 x.2

def Represents (cap : Nat) (a : Lanes) (x : Poly) :=
  ∀ i, i < 256 → Rep cap (read a i) (read x i)

variable {k l : Nat} {a b : I16} {x y : F}

theorem checked_add (ha : Rep k a x) (hb : Rep l b y) (safe : k + l ≤ 32768) :
    Fits16 (a.toInt + b.toInt) ∧ Rep (k + l) (a + b) (x + y) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  have h : Fits16 (a.toInt + b.toInt) := by omega
  refine ⟨h, ?_⟩
  simp only [Rep, residue, BitVec.toInt_add, bmod16 h, Ring.intCast_add, and_true]
  omega

theorem checked_sub (ha : Rep k a x) (hb : Rep l b y) (safe : k + l ≤ 32768) :
    Fits16 (a.toInt - b.toInt) ∧ Rep (k + l) (a - b) (x - y) := by
  obtain ⟨ha, rfl⟩ := ha
  obtain ⟨hb, rfl⟩ := hb
  have h : Fits16 (a.toInt - b.toInt) := by omega
  refine ⟨h, ?_⟩
  simp only [Rep, residue, BitVec.toInt_sub, bmod16 h, Ring.intCast_sub, and_true]
  omega

theorem rep_mulConst (ha : Rep k a x) (z : F) : Rep 3329 (mulConst a z) (x * z) :=
  ⟨mulConst_range a z, by rw [mulConst_residue, ha.2]⟩

theorem rep_barrett (ha : Rep k a x) : Rep 3329 (barrett a) x :=
  ⟨Nat.lt_of_le_of_lt (barrett_range a) (by decide), (barrett_residue _).trans ha.2⟩

def forwardOp (s : Stage) (b : Nat) (p : I16 × I16) : I16 × I16 :=
  let t := mulConst p.2 (factor (s.fwdIndex b))
  (p.1 + t, p.1 - t)

def inverseOp (s : Stage) (b : Nat) (p : I16 × I16) : I16 × I16 :=
  (barrett (p.1 + p.2), mulConst (p.2 - p.1) (factor (s.invIndex b)))

theorem forward_pair (s : Stage) {b : Nat} (hb : b < s.blocks)
    (safe : k + 3329 ≤ 32768) {p : I16 × I16} {v : F × F} (h : PairRep k p v) :
    PairRep (k + 3329) (forwardOp s b p) (s.forwardOp b v) := by
  have ht := rep_mulConst h.2 (factor (s.fwdIndex b))
  have hr : Rep 3329 (mulConst p.2 (factor (s.fwdIndex b))) (zeta (s.fwdIndex b) * v.2) := by
    rw [← factor_correct (s.table_bounds b hb).1.2, CommSemiring.mul_comm]
    exact ht
  exact ⟨(checked_add h.1 hr safe).2, (checked_sub h.1 hr safe).2⟩

theorem inverse_pair (s : Stage) {b : Nat} (hb : b < s.blocks)
    {p : I16 × I16} {v : F × F} (h : PairRep 3329 p v) :
    PairRep 3329 (inverseOp s b p) (s.inverseOp b v) := by
  have hsum := (checked_add h.1 h.2 (by decide)).2
  have hdiff := (checked_sub h.2 h.1 (by decide)).2
  unfold inverseOp
  rw [factor_correct (s.table_bounds b hb).2.2]
  exact ⟨rep_barrett hsum, rep_mulConst hdiff _⟩

/-- Lift any pairwise simulation to the 128 sequential in-place writes. -/
theorem refine_loop (s : Stage) (op : Nat → I16 × I16 → I16 × I16)
    (spec : Nat → F × F → F × F)
    (step : ∀ b, b < s.blocks → ∀ a x, PairRep k a x → PairRep l (op b a) (spec b x))
    {a : Lanes} {x : Poly} (h : Represents k a x) :
    Represents l (s.loop op a 128) (s.layer spec x) := by
  rw [s.loop_eq_layer]
  intro i hi
  obtain ⟨b, j, hb, hj, he⟩ := s.cover hi
  obtain ⟨hlt, hhi⟩ := s.bounds hb hj
  have hpair : PairRep k (s.pairAt a b j) (s.pairAt x b j) :=
    ⟨h _ (Nat.lt_trans hlt hhi), h _ hhi⟩
  have hs := step b hb _ _ hpair
  rw [← s.layer_pair op a hb hj, ← s.layer_pair spec x hb hj] at hs
  rcases he with rfl | rfl
  · exact hs.1
  · exact hs.2

end MlKem.Machine
