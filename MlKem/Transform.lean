import MlKem.Roots

/-! FIPS 203 Algorithms 9 and 10. The inverse consumes the same table in
reverse order and applies the inverse of 128 exactly once, after all layers. -/
namespace MlKem

def schedule : List Stage := [.l128, .l64, .l32, .l16, .l8, .l4, .l2]

def scale (c : F) (x : Poly) : Poly := x.map (c * ·)

theorem scale_scale (c d : F) (x : Poly) : scale c (scale d x) = scale (c * d) x := by
  apply Vector.ext
  intro i h
  simp only [scale, Vector.getElem_map]
  grind

theorem scale_one (x : Poly) : scale 1 x = x := by
  apply Vector.ext
  intro i h
  simp only [scale, Vector.getElem_map]
  grind

def ct (z : F) (p : F × F) : F × F := (p.1 + z * p.2, p.1 - z * p.2)
def gs (z : F) (p : F × F) : F × F := (p.1 + p.2, (p.2 - p.1) * z)

namespace Stage

def forwardOp (s : Stage) (b : Nat) := ct (zeta (s.fwdIndex b))
def inverseOp (s : Stage) (b : Nat) := gs (zeta (s.invIndex b))

def forward (s : Stage) := s.layer s.forwardOp
def inverse (s : Stage) := s.layer s.inverseOp

theorem inverse_forward (s : Stage) (x : Poly) : s.inverse (s.forward x) = scale 2 x := by
  apply s.ext
  intro b j hb hj
  rw [inverse, forward, s.layer_pair _ _ hb hj, s.layer_pair _ _ hb hj,
    scale, s.pair_map _ _ hb hj]
  have prod := s.inverse_twiddle hb
  apply Prod.ext <;> simp only [forwardOp, inverseOp, ct, gs, Prod.map] <;> grind

theorem forward_inverse (s : Stage) (x : Poly) : s.forward (s.inverse x) = scale 2 x := by
  apply s.ext
  intro b j hb hj
  rw [inverse, forward, s.layer_pair _ _ hb hj, s.layer_pair _ _ hb hj,
    scale, s.pair_map _ _ hb hj]
  have prod := s.inverse_twiddle hb
  apply Prod.ext <;> simp only [forwardOp, inverseOp, ct, gs, Prod.map] <;> grind

theorem forward_scale (s : Stage) (c : F) (x : Poly) :
    s.forward (scale c x) = scale c (s.forward x) := by
  apply s.ext
  intro b j hb hj
  rw [forward, scale, s.layer_pair _ _ hb hj, s.pair_map _ _ hb hj,
    scale, s.pair_map _ _ hb hj, s.layer_pair _ _ hb hj]
  apply Prod.ext <;> simp only [forwardOp, ct, Prod.map] <;> grind

theorem inverse_scale (s : Stage) (c : F) (x : Poly) :
    s.inverse (scale c x) = scale c (s.inverse x) := by
  apply s.ext
  intro b j hb hj
  rw [inverse, scale, s.layer_pair _ _ hb hj, s.pair_map _ _ hb hj,
    scale, s.pair_map _ _ hb hj, s.layer_pair _ _ hb hj]
  apply Prod.ext <;> simp only [inverseOp, gs, Prod.map] <;> grind

end Stage

def runForward : List Stage → Poly → Poly
  | [], x => x
  | s :: stages, x => runForward stages (s.forward x)

def runInverse : List Stage → Poly → Poly
  | [], x => x
  | s :: stages, x => s.inverse (runInverse stages x)

theorem forward_linear (stages : List Stage) (c : F) (x : Poly) :
    runForward stages (scale c x) = scale c (runForward stages x) := by
  induction stages generalizing x with
  | nil => rfl
  | cons s ss ih => rw [runForward, s.forward_scale, ih, runForward]

theorem unscaled_left (stages : List Stage) (x : Poly) :
    runInverse stages (runForward stages x) = scale (2 ^ stages.length) x := by
  induction stages generalizing x with
  | nil => simp [runForward, runInverse, scale_one]
  | cons s ss ih =>
    rw [runForward, runInverse, ih, s.inverse_scale, s.inverse_forward, scale_scale,
      List.length_cons, Fin.pow_succ]

theorem unscaled_right (stages : List Stage) (x : Poly) :
    runForward stages (runInverse stages x) = scale (2 ^ stages.length) x := by
  induction stages with
  | nil => simp [runForward, runInverse, scale_one]
  | cons s ss ih =>
    rw [runInverse, runForward, s.forward_inverse, forward_linear, ih, scale_scale,
      List.length_cons, Fin.pow_succ, Lean.Grind.CommSemiring.mul_comm]

def ntt (x : Poly) := runForward schedule x
def intt (x : Poly) := scale 3303 (runInverse schedule x)

theorem scale_factor : (3303 * 2 ^ schedule.length : F) = 1 := by decide

@[simp] theorem intt_ntt (x : Poly) : intt (ntt x) = x := by
  rw [ntt, intt, unscaled_left, scale_scale, scale_factor, scale_one]

@[simp] theorem ntt_intt (x : Poly) : ntt (intt x) = x := by
  rw [ntt, intt, forward_linear, unscaled_right, scale_scale, scale_factor, scale_one]

theorem ntt_injective {x y : Poly} (h : ntt x = ntt y) : x = y := by
  simpa using congrArg intt h

end MlKem
