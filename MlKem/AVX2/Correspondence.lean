import MlKem.AVX2.Trace

/-!
Relate every pre-shuffle snapshot to the corresponding portable prefix.
Forward words coincide exactly. Inverse words use different reduction
schedules, so compare residues and prove an explicit signed bound instead.
-/
namespace MlKem.AVX2
open Machine Lean.Grind

/-- Position in the ascending twiddle schedule. Inverse execution visits
these positions in reverse. -/
def slot : Stage → Fin 7
  | .l128 => 0 | .l64 => 1 | .l32 => 2 | .l16 => 3
  | .l8 => 4 | .l4 => 5 | .l2 => 6

def reverseSlot (s : Stage) : Fin 7 := ⟨6 - (slot s).val, by omega⟩

theorem schedule_slot (s : Stage) :
    schedule[(slot s).val]'(show (slot s).val < 7 from (slot s).isLt) = s ∧
    schedule.reverse[(reverseSlot s).val]'(show (reverseSlot s).val < 7 from (reverseSlot s).isLt) = s := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- Physical position → logical coefficient at capture time. -/
def layout : Stage → Perm
  | .l8 => packed8 | .l4 => packed4 | .l2 => packed2
  | _ => id

theorem layout_bound (s : Stage) : InBounds (layout s) := by
  intro i hi
  cases s with
  | l8 => exact (route8 i hi).1
  | l4 => exact (route4 i hi).1
  | l2 => exact (route2 i hi).1
  | _ => exact hi

/-- Logical coefficient → physical position. This composes the actual
unpack instructions in reverse order. -/
def position : Stage → Perm
  | .l8 => halves
  | .l4 => quarters ∘ halves
  | .l2 => join ∘ quarters ∘ halves
  | _ => id

set_option maxHeartbeats 1000000 in
theorem layout_inverse (s : Stage) : ∀ i, i < 256 →
    position s i < 256 ∧ layout s (position s i) = i ∧ position s (layout s i) = i := by
  cases s <;> crypto_table

private theorem permute_id (x : Lanes) : permute id x = x := by
  apply buffer_ext
  intro i hi
  rw [read_permute _ _ hi]
  rfl

private def parallelForward : List Stage → Lanes → Lanes
  | [], x => x
  | s :: ss, x => parallelForward ss (single forwardOp s x)

private theorem parallelForward_eq (ss : List Stage) (x : Lanes) :
    parallelForward ss x = forwardLayers ss x := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => rw [forwardLayers, Stage.loop_eq_layer, parallelForward, ih, single]

/-- No range hypothesis is needed for exact forward word agreement. -/
theorem forwardTrace_layout (s : Stage) (a : Lanes) :
    (forwardTrace a)[(slot s).val] =
      permute (layout s) (forwardLayers (schedule.take ((slot s).val + 1)) a) := by
  rw [← parallelForward_eq]
  simp only [forwardTrace, captureForward, long_correct route128, long_correct route64, long_correct route32,
    long_correct route16, applyRoute_correct route8, shuffle4, applyRoute_correct route4,
    shuffle2, applyRoute_correct route2]
  cases s <;> simp only [layout, permute_id] <;> rfl

theorem forwardTrace_lane (s : Stage) (a : Lanes) {i : Nat} (hi : i < 256) :
    read (forwardTrace a)[(slot s).val] i =
      read (forwardLayers (schedule.take ((slot s).val + 1)) a) (layout s i) := by
  rw [forwardTrace_layout, read_permute _ _ hi]

/-- Logical inverse snapshots with the packed implementation's *one*
intermediate reduction. The length-8 capture precedes this reduction. -/
private def lazyPrefix (s : Stage) (x : Lanes) : Lanes :=
  let a := single lazyOp .l2 x
  let b := single lazyOp .l4 a
  let c := single lazyOp .l8 b
  let d := single lazyOp .l16 (c.map barrett)
  let e := single lazyOp .l32 d
  let f := single lazyOp .l64 e
  let g := single lazyOp .l128 f
  match s with
  | .l2 => a | .l4 => b | .l8 => c | .l16 => d
  | .l32 => e | .l64 => f | .l128 => g

private theorem inverseTrace_layout (s : Stage) (a : Lanes) :
    (inverseTrace a)[(reverseSlot s).val] = permute (layout s) (lazyPrefix s a) := by
  simp only [inverseTrace, captureInverse, shuffle4, shuffle2, applyRoute_correct route2, restore4,
    applyRoute_correct route4, restore8, applyRoute_correct route8, restore, long_correct route16,
    long_correct route32, long_correct route64, long_correct route128]
  cases s <;> simp only [layout, permute_id] <;> rfl

/-- Strict absolute-value bounds for signed AVX2 words after each layer. -/
def inverseCap : Stage → Nat
  | .l2 => 6658 | .l4 => 13316 | .l8 => 26632
  | .l16 => 3330 | .l32 => 6660 | .l64 => 13320 | .l128 => 26640

private theorem lazyPrefix_rep (s : Stage) (x : Poly) :
    Represents (inverseCap s) (lazyPrefix s (load x))
      (runInverse (schedule.drop (slot s).val) x) := by
  have a := lazy_stage .l2 (initial x)
  have b := lazy_stage .l4 a
  have c := lazy_stage .l8 b
  have d := lazy_stage .l16 (midpoint c)
  have e := lazy_stage .l32 d
  have f := lazy_stage .l64 e
  have g := lazy_stage .l128 f
  cases s with
  | l2 => exact a
  | l4 => exact b
  | l8 => exact c
  | l16 => exact d
  | l32 => exact e
  | l64 => exact f
  | l128 => exact g

theorem inverseTrace_lane (s : Stage) (x : Poly) {i : Nat} (hi : i < 256) :
    Rep (inverseCap s) (read (inverseTrace (load x))[(reverseSlot s).val] i)
      (read (runInverse (schedule.drop (slot s).val) x) (layout s i)) := by
  rw [inverseTrace_layout, read_permute _ _ hi]
  exact lazyPrefix_rep s x _ (layout_bound s i hi)

/-- The portable implementation reduces sums at every step. Compare the two
machine traces *before* final scaling, at arbitrary stages and physical lanes. -/
theorem inverseTrace_residue (s : Stage) (x : Poly) {i : Nat} (hi : i < 256) :
    residue (read (inverseTrace (load x))[(reverseSlot s).val] i) =
      residue (read (inverseLayers (schedule.drop (slot s).val) (load x)) (layout s i)) := by
  have hp := inverse_invariant (schedule.drop (slot s).val) (initial x) _ (layout_bound s i hi)
  exact (inverseTrace_lane s x hi).2.trans hp.2.symm

theorem inverseTrace_difference (s : Stage) (x : Poly) {i : Nat} (hi : i < 256) :
    (3329 : Int) ∣ (read (inverseTrace (load x))[(reverseSlot s).val] i).toInt -
      (read (inverseLayers (schedule.drop (slot s).val) (load x)) (layout s i)).toInt := by
  have h := inverseTrace_residue s x hi
  rw [residue, residue, IsCharP.intCast_ext_iff 3329, Int.emod_eq_emod_iff_emod_sub_eq_zero] at h
  exact Int.dvd_iff_emod_eq_zero.mpr h

end MlKem.AVX2
