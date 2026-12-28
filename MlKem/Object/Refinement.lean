import MlKem.Object.Certificate
import MlKem.Dot
import MlKem.Object.Execute

/-!
Compose both byte-decoded vector cores with the existing word-level
canonicalizer and prepared multiply-accumulator. The latter two lie outside
the two extracted sections. The portable specification uses direct
evaluation and signed schoolbook convolution.
-/
namespace MlKem.Object
open Machine CryptoAutomation.Symbolic

theorem initial_eq (inv : Bool) (x : Lanes) (other : File I16) :
    mapFile (Term.eval words (denote inv x other)) (names inv) = initial inv x other := by
  funext i j
  simp only [mapFile, names, initial]
  split <;> rfl

def core (inv : Bool) (x : Lanes) (other : File I16) :=
  runWords inv (program inv) x other

/-- Includes the midpoint and output scaling or reduction. No assumption
on source coefficients, unused registers or scratch data is necessary. -/
theorem core_correct (inv : Bool) (x : Lanes) (other : File I16) :
    core inv x other = target inv x (finish inv) := by
  apply buffer_ext
  intro i hi
  have h := output_eq (valid inv x other) (names inv) (program inv) _ _ _ (checked inv i hi)
  rw [initial_eq] at h
  rw [core, runWords, read_get _ hi, Vector.getElem_ofFn, Replay.read_execute]
  exact h

def forward (x : Lanes) := (core false x (fun _ _ => 0)).map canonicalize
def inverse (x : Lanes) := (core true x (fun _ _ => 0)).map canonicalize

theorem forward_eq (x : Lanes) : forward x = Source.Simd.forward x := by
  rw [forward, core_correct, Source.Simd.forward_eq, AVX2.forward,
    AVX2.forwardShort_eq, AVX2.forwardLong_eq]
  change ((target false x 7).map barrett).map canonicalize = _
  rw [Vector.map_map]
  rfl

theorem inverse_eq (x : Lanes) : inverse x = Source.Simd.inverse x := by
  rw [inverse, core_correct, Source.Simd.inverse_eq, AVX2.inverse,
    AVX2.inverseLong_eq, AVX2.inverseShort_eq]
  change ((target true x 8).map (mulConst · invScale)).map canonicalize = _
  rw [Vector.map_map]
  rfl

theorem forward_direct (x : Poly) : forward (load x) = load (direct x) := by
  rw [forward_eq, Source.Simd.forward_direct]

theorem inverse_correct (x : Poly) : inverse (load x) = load (intt x) := by
  rw [inverse_eq, Source.Simd.inverse_correct]

theorem product_correct (a b : Poly) :
    inverse (Source.multiply (forward (load a)) (forward (load b))) =
      load (schoolbook a b) := by
  rw [inverse_eq, forward_eq, forward_eq, Source.Simd.product_correct]

theorem dot_correct (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    Source.dotWith forward inverse (ps.map loadPair) = load (dotSpec ps) := by
  rw [funext forward_eq, funext inverse_eq]
  exact Source.Simd.dot_correct ps hk

end MlKem.Object
