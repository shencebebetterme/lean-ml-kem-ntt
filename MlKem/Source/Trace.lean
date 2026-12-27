import MlKem.AVX2.Correspondence
import MlKem.Source.Refinement

/-!
Executable traces used by the Rust cross-check. Both paths use the generated
butterfly quotations. The portable trace scans the original schedule once.
-/
namespace MlKem.Source
open Machine AVX2

def snapshots (ss : List (Stage × Nat)) (op : Op I16) (x : Lanes) :
    Vector Lanes ss.length :=
  let step := fun (a : Lanes) (p : Stage × Nat) => p.1.loop (op p.1) a (p.1.len * p.2)
  ⟨(ss.scanl step x).tail.toArray, by simp⟩

theorem snapshots_get (ss : List (Stage × Nat)) (op : Op I16) (x : Lanes)
    {i : Nat} (hi : i < ss.length) :
    (snapshots ss op x)[i] = run (ss.take (i+1)) op x := by
  simp only [snapshots, Vector.getElem_mk, List.getElem_toArray, List.getElem_tail,
    List.getElem_scanl, run]

def forwardTrace (a : Lanes) : Vector Lanes 7 := snapshots forwardSchedule forwardOp a
def inverseTrace (a : Lanes) : Vector Lanes 7 := snapshots inverseSchedule inverseOp a

theorem forwardTrace_prefix (s : Stage) (a : Lanes) :
    (forwardTrace a)[(slot s).val] =
      forwardLayers (schedule.take ((slot s).val + 1)) a := by
  refine (snapshots_get forwardSchedule forwardOp a (slot s).isLt).trans ?_
  rw [forwardOp_eq]
  cases s <;> rfl

theorem inverseTrace_prefix (s : Stage) (a : Lanes) :
    (inverseTrace a)[(reverseSlot s).val] =
      inverseLayers (schedule.drop (slot s).val) a := by
  refine (snapshots_get inverseSchedule inverseOp a (reverseSlot s).isLt).trans ?_
  rw [inverseOp_eq]
  cases s <;> rfl

namespace Simd

def forwardTrace (x : Lanes) : Vector Lanes 7 :=
  ⟨(forwardProgram x).trace, by rfl⟩

def inverseTrace (x : Lanes) : Vector Lanes 7 :=
  ⟨(inverseProgram x).trace, by rfl⟩

theorem forwardTrace_eq (x : Lanes) : forwardTrace x = AVX2.forwardTrace x := by
  apply Vector.toArray_inj.mp
  exact congrArg Run.trace (forwardProgram_eq x)

theorem inverseTrace_eq (x : Lanes) : inverseTrace x = AVX2.inverseTrace x := by
  apply Vector.toArray_inj.mp
  exact congrArg Run.trace (inverseProgram_eq x)

/-- All 256 physical positions, all seven forward snapshots, even on
non-canonical input words. -/
theorem forwardTrace_agree (s : Stage) (a : Lanes) {i : Nat} (hi : i < 256) :
    read (forwardTrace a)[(slot s).val] i =
      read (Source.forwardTrace a)[(slot s).val] (layout s i) := by
  rw [forwardTrace_eq, forwardTrace_prefix]
  exact AVX2.forwardTrace_lane s a hi

/-- Under canonical loading, the packed forward prefix also inherits
the word bound and field interpretation of the sequential loop. -/
theorem forwardTrace_coefficient (s : Stage) (x : Poly) {j : Nat} (hj : j < 256) :
    Rep (3329 + ((slot s).val + 1) * 3329)
      (read (forwardTrace (load x))[(slot s).val] (position s j))
      (read (runForward (schedule.take ((slot s).val + 1)) x) j) := by
  obtain ⟨hi, heq, _⟩ := layout_inverse s j hj
  rw [forwardTrace_agree s _ hi, forwardTrace_prefix, heq]
  have h := lazy_bound x ((slot s).val + 1) j hj
  rw [List.length_take, show schedule.length = 7 by rfl, Nat.min_eq_left (slot s).isLt] at h
  exact h

/-- A packed sum can differ from the corresponding portable sum by several
moduli. This is an integer subtraction of the signed model words. -/
theorem inverseTrace_difference (s : Stage) (x : Poly) {i : Nat} (hi : i < 256) :
    (3329 : Int) ∣ (read (inverseTrace (load x))[(reverseSlot s).val] i).toInt -
      (read (Source.inverseTrace (load x))[(reverseSlot s).val] (layout s i)).toInt := by
  rw [inverseTrace_eq, inverseTrace_prefix]
  exact AVX2.inverseTrace_difference s x hi

/-- A coefficient chosen in the explorer has a unique physical position.
Give its signed bound and its residue at that exact position. -/
theorem inverseTrace_coefficient (s : Stage) (x : Poly) {j : Nat} (hj : j < 256) :
    Rep (inverseCap s)
      (read (inverseTrace (load x))[(reverseSlot s).val] (position s j))
      (read (runInverse (schedule.drop (slot s).val) x) j) := by
  obtain ⟨hi, heq, _⟩ := layout_inverse s j hj
  rw [inverseTrace_eq]
  have h := AVX2.inverseTrace_lane s x hi
  rw [heq] at h
  exact h

/-- The explorer shows this *computed* input to the length-16 layer.
The preceding packed output has already been captured at length 8. -/
def inverseMidpoint (a : Lanes) : Lanes :=
  (rearrange swap_halves (inverseTrace a)[2]).map reduce

theorem inverseMidpoint_rep (x : Poly) :
    Represents 1665 (inverseMidpoint (load x))
      (Stage.l8.inverse (Stage.l4.inverse (Stage.l2.inverse x))) := by
  rw [inverseMidpoint, halves_eq, reduce_eq]
  apply midpoint (k := 26632)
  intro j hj
  rw [read_permute _ _ hj]
  exact inverseTrace_coefficient .l8 x hj

end Simd
end MlKem.Source
