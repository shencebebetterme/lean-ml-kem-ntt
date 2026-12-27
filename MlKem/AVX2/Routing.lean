import MlKem.AVX2.Shuffle

/-! Prove the lane sources and the block that supplies each twiddle. -/
namespace MlKem.AVX2

structure Route where
  a : Nat
  b : Nat
  block : Nat
  low : Bool

/-- One pair of registers for a short stage. Block index is the offset
used by Lanes::new in both the ascending and descending tables. -/
def short (repeatLen i : Nat) : Route :=
  let pair := i / 32
  let lane := i % 16
  let offset := pair * (16 / repeatLen) + lane / repeatLen
  ⟨32*pair + lane, 32*pair + 16 + lane, offset, i % 32 < 16⟩

/-- Whole-vector stages split blocks of 2·width registers in half. -/
def long (width i : Nat) : Route :=
  let vec := i / 16
  let lane := i % 16
  let b := vec / (2*width)
  let v := b*(2*width) + vec%width
  ⟨16*v + lane, 16*(v+width) + lane, b, vec%(2*width) < width⟩

abbrev Matches (s : Stage) (p : Perm) (r : Nat → Route) (i : Nat) : Prop :=
  let j := p i
  let b := s.block j
  let k := s.offset j
  j < 256 ∧ (r i).a < 256 ∧ (r i).b < 256 ∧
  (r i).block = b ∧ p (r i).a = s.lo b k ∧ p (r i).b = s.hi b k ∧
  (r i).low = decide (j % s.span < s.len)

def Correct (s : Stage) (p : Perm) (r : Nat → Route) := ∀ i, i < 256 → Matches s p r i

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem route128 : Correct .l128 id (long 8) := by apply check_range; decide +kernel
theorem route64 : Correct .l64 id (long 4) := by apply check_range; decide +kernel
theorem route32 : Correct .l32 id (long 2) := by apply check_range; decide +kernel
theorem route16 : Correct .l16 id (long 1) := by apply check_range; decide +kernel
theorem route8 : Correct .l8 packed8 (short 8) := by apply check_range; decide +kernel
theorem route4 : Correct .l4 packed4 (short 4) := by apply check_range; decide +kernel
theorem route2 : Correct .l2 packed2 (short 2) := by apply check_range; decide +kernel

variable {α : Type} [Inhabited α]

def applyRoute (r : Nat → Route) (op : Nat → α × α → α × α) (x : Buffer α) : Buffer α :=
  Vector.ofFn fun i =>
    let row := r i
    let pair := op row.block (read x row.a, read x row.b)
    if row.low then pair.1 else pair.2

theorem applyRoute_correct {s : Stage} {p : Perm} {r : Nat → Route} (h : Correct s p r)
    (op : Nat → α × α → α × α) (x : Buffer α) :
    applyRoute r op (permute p x) = permute p (s.layer op x) := by
  apply buffer_ext
  intro i hi
  obtain ⟨hp, ha, hb, he, hl, hh, hs⟩ := h i hi
  rw [read_permute _ _ hi, applyRoute, read_get _ hi, Vector.getElem_ofFn,
    Stage.layer, read_get _ hp, Vector.getElem_ofFn]
  simp only [read_permute _ _ ha, read_permute _ _ hb, Stage.pairAt,
    he, hl, hh, hs, decide_eq_true_eq]

theorem long_correct {s : Stage} {w : Nat} (h : Correct s id (long w))
    (op : Nat → α × α → α × α) (x : Buffer α) : applyRoute (long w) op x = s.layer op x := by
  have eq (y : Buffer α) : permute id y = y := by
    apply buffer_ext
    intro i hi
    rw [read_permute _ _ hi]
    rfl
  simpa only [eq] using applyRoute_correct h op x

end MlKem.AVX2
