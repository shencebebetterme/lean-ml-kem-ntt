import CryptoAutomation.Sequence
import MlKem.Source.Refinement

/-!
One inverse after summing many products. The coefficient specification has
no transforms. Its algebraic correctness is independent of the upper bound
on the number of terms in the RustCrypto word accumulator.
-/

namespace MlKem
open Machine

def zeroPoly : Poly := Vector.replicate 256 0

def addPoly (x y : Poly) : Poly :=
  Vector.ofFn fun i => read x i.val + read y i.val

theorem read_zero {j : Nat} (hj : j < 256) : read zeroPoly j = 0 := by
  rw [zeroPoly, read_get _ hj, Vector.getElem_replicate]

theorem read_add (x y : Poly) {j : Nat} (hj : j < 256) :
    read (addPoly x y) j = read x j + read y j := by
  rw [addPoly, read_get _ hj, Vector.getElem_ofFn]

theorem coord_add (x y : Poly) {i : Nat} (hi : i < 128) :
    coord (addPoly x y) i = addPair (coord x i) (coord y i) := by
  rw [coord, read_add _ _ (by omega), read_add _ _ (by omega)]
  rfl

private theorem component_add (x y : Poly) (i : Nat) {d : Nat} (hd : d < 2) :
    component (addPoly x y) i d = component x i d + component y i d := by
  unfold component
  have h := eval_linear (gamma i) 1 (fun j => read x (2*j+d)) (fun j => read y (2*j+d)) 128
  simp only [Lean.Grind.Semiring.one_mul] at h
  rw [← h]
  exact eval_congr (fun _ _ => read_add _ _ (by omega))

theorem ntt_add (x y : Poly) : ntt (addPoly x y) = addPoly (ntt x) (ntt y) := by
  apply coord_ext
  intro i hi
  rw [coord_add _ _ hi, coord_ntt _ hi, coord_ntt _ hi, coord_ntt _ hi,
    component_add _ _ _ (by decide), component_add _ _ _ (by decide)]
  rfl

theorem ntt_zero : ntt zeroPoly = zeroPoly := by
  have hz : addPoly zeroPoly zeroPoly = zeroPoly := by
    apply buffer_ext
    intro j hj
    rw [read_add _ _ hj, read_zero hj]
    rfl
  apply buffer_ext
  intro j hj
  have h := congrArg (fun p => read p j) (ntt_add zeroPoly zeroPoly)
  rw [hz, read_add _ _ hj] at h
  rw [read_zero hj]
  grind

def coefficientStep (s : Poly) (p : Poly × Poly) : Poly := addPoly s (schoolbook p.1 p.2)

/-- Sum of independent negacyclic schoolbook products. -/
def dotSpec (ps : List (Poly × Poly)) : Poly := ps.foldl coefficientStep zeroPoly

def nttPair (p : Poly × Poly) := (ntt p.1, ntt p.2)

/-- Algebraic equality for any list length. A single quadratic component
of the running NTT represents the corresponding sum of products. -/
theorem ntt_dot (ps : List (Poly × Poly)) : ntt (dotSpec ps) = sumNTT (ps.map nttPair) := by
  apply coord_ext
  intro i hi
  rw [sumNTT, assemble_coord _ hi, dotSpec]
  symm
  refine CryptoAutomation.Sequence.fold_rel
    (R := fun v s => v = coord (ntt s) i) ?_ ps ?_
  · intro v s p h
    rw [h, coefficientStep, ntt_add, ntt_schoolbook, coord_add _ _ hi,
      multiplyNTTs, assemble_coord _ hi]
    rfl
  · rw [ntt_zero, coord, read_zero (by omega), read_zero (by omega)]

namespace Source

/-- Both paths use the same prepared right operands and wide accumulation.
Only the forward and inverse transforms depend on the backend. -/
def dotWith (f g : Lanes → Lanes) (ps : List (Lanes × Lanes)) :=
  g (Source.accumulate (ps.map (Prod.map f f)))

theorem dotWith_correct {f g : Lanes → Lanes}
    (hf : ∀ x : Poly, f (load x) = load (ntt x))
    (hg : ∀ x : Poly, g (load x) = load (intt x))
    (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    dotWith f g (ps.map loadPair) = load (dotSpec ps) := by
  have e : (ps.map loadPair).map (Prod.map f f) = (ps.map nttPair).map loadPair := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply, loadPair, Prod.map, hf, nttPair]
  rw [dotWith, e, Source.accumulate_correct _ (by simpa), ← ntt_dot, hg, intt_ntt]

def dot := dotWith forward inverse

theorem dot_correct (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    dot (ps.map loadPair) = load (dotSpec ps) :=
  dotWith_correct (fun x => by rw [forward_eq, Machine.forward_correct]) inverse_correct ps hk

namespace Simd

def dot := dotWith forward inverse

theorem dot_correct (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    dot (ps.map loadPair) = load (dotSpec ps) :=
  dotWith_correct (fun x => by rw [forward_eq, AVX2.forward_portable, Machine.forward_correct])
    inverse_correct ps hk

end Simd
end Source
end MlKem
