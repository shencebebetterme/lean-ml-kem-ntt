import MlKem.Object.Mac
import MlKem.Object.Certificate
import MlKem.Dot
import MlKem.Object.Execute

/-!
Compose five decoded arithmetic regions. The right side uses direct
evaluation and signed schoolbook convolution. Intermediate source theorems
connect the byte-level programs to the existing field proofs.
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

def transform (inv : Bool) (x : Lanes) (coreScratch signScratch : File I16) :=
  Canonical.execute (core inv x coreScratch) signScratch

theorem transform_eq (inv : Bool) (x : Lanes) (u v : File I16) :
    transform inv x u v = (target inv x (finish inv)).map canonicalize := by
  rw [transform, Canonical.correct, core_correct]

def forward (x : Lanes) := transform false x (fun _ _ => 0) (fun _ _ => 0)
def inverse (x : Lanes) := transform true x (fun _ _ => 0) (fun _ _ => 0)
def accumulate (ps : List (Lanes × Lanes)) := Mac.execute ps (fun _ _ => 0)
def multiply (a b : Lanes) := accumulate [(a, b)]
def dot (ps : List (Lanes × Lanes)) :=
  inverse (accumulate (ps.map (Prod.map forward forward)))

theorem accumulate_eq (ps : List (Lanes × Lanes)) : accumulate ps = Source.accumulate ps :=
  Mac.correct ps _

theorem multiply_eq (a b : Lanes) : multiply a b = Source.multiply a b :=
  accumulate_eq [(a, b)]

theorem forward_eq (x : Lanes) : forward x = Source.Simd.forward x := by
  rw [forward, transform_eq, Source.Simd.forward_eq, AVX2.forward,
    AVX2.forwardShort_eq, AVX2.forwardLong_eq]
  change ((target false x 7).map barrett).map canonicalize = _
  rw [Vector.map_map]
  rfl

theorem inverse_eq (x : Lanes) : inverse x = Source.Simd.inverse x := by
  rw [inverse, transform_eq, Source.Simd.inverse_eq, AVX2.inverse,
    AVX2.inverseLong_eq, AVX2.inverseShort_eq]
  change ((target true x 8).map (mulConst · invScale)).map canonicalize = _
  rw [Vector.map_map]
  rfl

theorem forward_direct (x : Poly) : forward (load x) = load (direct x) := by
  rw [forward_eq, Source.Simd.forward_direct]

theorem inverse_correct (x : Poly) : inverse (load x) = load (intt x) := by
  rw [inverse_eq, Source.Simd.inverse_correct]

theorem product_correct (a b : Poly) :
    inverse (multiply (forward (load a)) (forward (load b))) =
      load (schoolbook a b) := by
  rw [inverse_eq, multiply_eq, forward_eq, forward_eq, Source.Simd.product_correct]

theorem dot_correct (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    dot (ps.map loadPair) = load (dotSpec ps) := by
  rw [dot, accumulate_eq, funext forward_eq, funext inverse_eq]
  exact Source.Simd.dot_correct ps hk

/- Dynamic vector writes in one call to each of the three extra
intervals. The MAC contains one step for each pair in the input. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem arithmetic_counts :
    Canonical.program.length = 290 ∧ Prepare.program.length = 220 ∧
    Mac.program.init.length = 33 ∧ Mac.program.step.length = 256 ∧
    Mac.program.finish.length = 226 := by decide +kernel

end MlKem.Object
