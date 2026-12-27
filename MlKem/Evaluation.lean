import MlKem.Transform

/-!
Direct specification of the incomplete NTT. For either parity, the 128 output
coordinates are evaluations at the odd powers of 17 in bit-reversed order.
The proof follows a *single* chosen output through progressively smaller blocks.
-/
namespace MlKem
open Lean.Grind

/-- Sum of f(j)·g^j for 0 ≤ j < n. -/
def eval (g : F) (f : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => eval g f n + g ^ n * f n

theorem eval_congr {g : F} {a b : Nat → F} {n : Nat} (h : ∀ j, j < n → a j = b j) :
    eval g a n = eval g b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [eval, eval, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem eval_split (g : F) (f : Nat → F) (m n : Nat) :
    eval g f (m + n) = eval g f m + g ^ m * eval g (fun j => f (m + j)) n := by
  induction n with
  | zero => rw [Nat.add_zero, eval]; grind
  | succ n ih =>
    rw [Nat.add_succ, eval, ih, eval, Semiring.pow_add]
    grind

theorem eval_halves (g : F) (f : Nat → F) {n h : Nat} (e : n = h + h) :
    eval g f n = eval g f h + g ^ h * eval g (fun j => f (h + j)) h :=
  e.symm ▸ eval_split g f h h

theorem eval_linear (g c : F) (a b : Nat → F) (n : Nat) :
    eval g (fun j => a j + c * b j) n = eval g a n + c * eval g b n := by
  induction n with
  | zero => simp only [eval]; grind
  | succ n ih => rw [eval, ih, eval, eval]; grind

/-- Value of the parity-d subpolynomial in the h-pair block containing i. -/
def project (h i d : Nat) (x : Poly) :=
  eval (gamma i) (fun j => read x (2 * (h * (i / h) + j) + d)) h

namespace Stage
variable (s : Stage)

theorem child_start (i : Nat) :
    s.half * (i / s.half) = s.len * (i / s.len) +
      if i % s.len < s.half then 0 else s.half := by
  have hd : s.half ∣ s.len := ⟨2, by rw [Nat.mul_two, ← s.len_eq]⟩
  have hm := Nat.mod_mod_of_dvd i hd
  have h := Nat.div_add_mod i s.len
  have h' := Nat.div_add_mod i s.half
  have r := Nat.mod_lt i s.pos
  have l := s.len_eq
  split
  next hl => rw [Nat.mod_eq_of_lt hl] at hm; omega
  next hl =>
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hl), Nat.mod_eq_of_lt (by omega)] at hm
    omega

private theorem selected_lane {i d j : Nat} (hi : i < 128) (hd : d < 2)
    (hj : j < s.half) (x : Poly) :
    read (s.forward x) (2 * (s.half * (i / s.half) + j) + d) =
      read x (2 * (s.len * (i / s.len) + j) + d) +
      gamma i ^ s.half * read x (2 * (s.len * (i / s.len) + (s.half + j)) + d) := by
  have hb : i / s.len < s.blocks := by
    rwa [Nat.div_lt_iff_lt_mul s.pos, Nat.mul_comm, s.pairs]
  have hp : 2 * j + d < s.len := by have := s.len_eq; omega
  have hl : 2 * (s.len * (i / s.len) + j) + d = s.lo (i / s.len) (2 * j + d) := by
    unfold lo span
    rw [Nat.add_mul]
    omega
  have hh : 2 * (s.len * (i / s.len) + (s.half + j)) + d =
      s.hi (i / s.len) (2 * j + d) := by
    unfold Stage.hi span
    rw [Nat.add_mul]
    have := s.len_eq
    omega
  have hpair := s.layer_pair s.forwardOp x hb hp
  rw [s.child_start, s.phase hi, hl, hh, forward]
  split
  next =>
    rw [Nat.add_zero, hl]
    exact congrArg Prod.fst hpair
  next =>
    rw [Nat.add_assoc (s.len * (i / s.len)) s.half j, hh]
    have h := congrArg Prod.snd hpair
    simp only [pairAt, forwardOp, ct] at h
    rw [h]
    grind

/-- One layer preserves the selected evaluation, halving the block length. -/
theorem project_forward {i d : Nat} (hi : i < 128) (hd : d < 2) (x : Poly) :
    project s.half i d (s.forward x) = project s.len i d x := by
  unfold project
  rw [eval_halves _ _ s.len_eq, ← eval_linear]
  exact eval_congr (fun _ hj => s.selected_lane hi hd hj x)

end Stage

/-- Evaluate the even or odd part at γᵢ = 17^(2·BitRev₇(i)+1). -/
def component (x : Poly) (i d : Nat) := eval (gamma i) (fun j => read x (2*j+d)) 128

theorem project_first {i : Nat} (hi : i < 128) (d : Nat) (x : Poly) :
    project 128 i d x = component x i d := by
  simp [project, component, Nat.div_eq_of_lt hi]

theorem project_last (i d : Nat) (x : Poly) : project 1 i d x = read x (2*i+d) := by
  simp [project, eval, Semiring.one_mul]

/-- FIPS 203 §4.3, expressed independently of the butterfly schedule. -/
theorem ntt_component (x : Poly) {i d : Nat} (hi : i < 128) (hd : d < 2) :
    read (ntt x) (2*i+d) = component x i d := by
  rw [← project_last]
  simp only [ntt, schedule, runForward]
  erw [Stage.project_forward .l2 hi hd, Stage.project_forward .l4 hi hd,
    Stage.project_forward .l8 hi hd, Stage.project_forward .l16 hi hd,
    Stage.project_forward .l32 hi hd, Stage.project_forward .l64 hi hd,
    Stage.project_forward .l128 hi hd]
  exact project_first hi d x

def direct (x : Poly) : Poly :=
  Vector.ofFn fun i => component x (i.val / 2) (i.val % 2)

theorem ntt_eq_direct (x : Poly) : ntt x = direct x := by
  apply buffer_ext
  intro j hj
  rw [direct, read_get (i := j) (Vector.ofFn _) hj, Vector.getElem_ofFn]
  have e := ntt_component x (i := j / 2) (d := j % 2) (by omega) (by omega)
  rwa [Nat.div_add_mod] at e

end MlKem
