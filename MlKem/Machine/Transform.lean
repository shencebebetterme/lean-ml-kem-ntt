import MlKem.Machine.Butterfly
import MlKem.Evaluation

/-! Portable word-level transforms. The loop and word semantics are executable
and also form the left sides of the refinement theorems. -/

namespace MlKem.Machine
open Lean.Grind

def load (x : Poly) : Lanes := x.map liftF

def forwardLayers : List Stage → Lanes → Lanes
  | [], a => a
  | s :: ss, a => forwardLayers ss (s.loop (forwardOp s) a 128)

def inverseLayers : List Stage → Lanes → Lanes
  | [], a => a
  | s :: ss, a => s.loop (inverseOp s) (inverseLayers ss a) 128

def forward (a : Lanes) : Lanes :=
  (forwardLayers schedule a).map fun x => canonicalize (barrett x)

def inverse (a : Lanes) : Lanes :=
  (inverseLayers schedule a).map fun x => canonicalize (mulConst x invScale)

theorem initial (x : Poly) : Represents 3329 (load x) x := by
  intro i hi
  rw [load, read_map _ _ hi]
  exact ⟨by rw [toInt_lift]; exact (read x i).isLt, residue_lift _⟩

/-- A partial schedule can start with any bound for which there is headroom. -/
theorem forward_invariant (ss : List Stage) {k : Nat} {a : Lanes} {x : Poly}
    (h : Represents k a x) (safe : k + ss.length * 3329 ≤ 32768) :
    Represents (k + ss.length * 3329) (forwardLayers ss a) (runForward ss x) := by
  induction ss generalizing k a x with
  | nil => simpa [forwardLayers, runForward] using h
  | cons s ss ih =>
    rw [List.length_cons, Nat.succ_mul] at safe
    have headroom : k + 3329 ≤ 32768 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 3329 _) k) safe
    have step : Represents (k+3329) (s.loop (forwardOp s) a 128) (s.forward x) :=
      refine_loop s _ _ (fun _ hb _ _ hp => forward_pair s hb headroom hp) h
    rw [List.length_cons, Nat.succ_mul, forwardLayers, runForward,
      show k + (ss.length * 3329 + 3329) = (k + 3329) + ss.length * 3329 by omega]
    exact ih step (by omega)

/-- Includes every intermediate prefix, before final reduction. -/
theorem lazy_bound (x : Poly) (n : Nat) :
    Represents (3329 + (schedule.take n).length * 3329)
      (forwardLayers (schedule.take n) (load x)) (runForward (schedule.take n) x) := by
  apply forward_invariant _ (initial x)
  rw [List.length_take, show schedule.length = 7 by rfl]
  omega

theorem inverse_invariant (ss : List Stage) {a : Lanes} {x : Poly}
    (h : Represents 3329 a x) :
    Represents 3329 (inverseLayers ss a) (runInverse ss x) := by
  induction ss with
  | nil => exact h
  | cons s ss ih =>
    rw [inverseLayers, runInverse]
    exact refine_loop s _ _ (fun _ hb _ _ hp => inverse_pair s hb hp) ih

theorem forward_correct (x : Poly) : forward (load x) = load (ntt x) := by
  have h := forward_invariant schedule (initial x) (by decide)
  apply buffer_ext
  intro i hi
  conv => rhs; unfold load
  rw [forward, read_map _ _ hi, read_map _ _ hi, reduce_canonical,
    (h i hi).2]
  rfl

theorem inverse_correct (x : Poly) : inverse (load x) = load (intt x) := by
  have h := inverse_invariant schedule (initial x)
  apply buffer_ext
  intro i hi
  conv => rhs; unfold load
  rw [inverse, read_map _ _ hi, read_map _ _ hi, intt, scale, read_map _ _ hi]
  have hr := rep_mulConst (h i hi) invScale
  have := hr.1
  rw [canonicalize_exact _ (by omega), hr.2, scale_checked.1, CommSemiring.mul_comm]

theorem forward_direct (x : Poly) : forward (load x) = load (direct x) := by
  rw [forward_correct, ntt_eq_direct]

theorem inverse_forward (x : Poly) : inverse (forward (load x)) = load x := by
  rw [forward_correct, inverse_correct, intt_ntt]

theorem forward_inverse (x : Poly) : forward (inverse (load x)) = load x := by
  rw [inverse_correct, forward_correct, ntt_intt]

end MlKem.Machine
