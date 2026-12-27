import MlKem.AVX2.Network
import MlKem.Machine.Transform

/-!
A lane model of the x86-64 AVX2 path. The inverse differs from the portable
kernel: sums are reduced only once, between the short and long stages.
-/
namespace MlKem.AVX2
open Machine

def forward (x : Lanes) : Lanes :=
  (forwardShort Machine.forwardOp (forwardLong Machine.forwardOp x)).map
    fun a => canonicalize (barrett a)

theorem forward_portable (x : Lanes) : forward x = Machine.forward x := by
  simp only [forward, Machine.forward, forwardShort_eq, forwardLong_eq, single, schedule,
    forwardLayers, Stage.loop_eq_layer]

theorem forward_direct (x : Poly) : forward (load x) = load (direct x) := by
  rw [forward_portable, Machine.forward_direct]

/-- The AVX2 sum stays lazy. Its partner is reduced by the multiplication. -/
def lazyOp (s : Stage) (b : Nat) (p : I16 × I16) : I16 × I16 :=
  (p.1 + p.2, mulConst (p.2 - p.1) (factor (s.invIndex b)))

def inverse (x : Lanes) : Lanes :=
  let shortResult := inverseShort lazyOp x
  let longResult := inverseLong lazyOp (shortResult.map barrett)
  longResult.map fun a => canonicalize (mulConst a invScale)

theorem lazy_pair {k : Nat} (s : Stage) {b : Nat} (hb : b < s.blocks)
    (lower : 3329 ≤ k + k) (upper : k + k ≤ 32768)
    {p : I16 × I16} {v : F × F} (h : PairRep k p v) :
    PairRep (k+k) (lazyOp s b p) (s.inverseOp b v) := by
  have hdiff := (checked_sub h.2 h.1 upper).2
  have hm := rep_mulConst hdiff (zeta (s.invIndex b))
  unfold lazyOp
  rw [factor_correct (s.table_bounds b hb).2.2]
  exact ⟨(checked_add h.1 h.2 upper).2, Nat.lt_of_lt_of_le hm.1 lower, hm.2⟩

theorem lazy_stage (s : Stage) {k : Nat} {a : Lanes} {x : Poly} (h : Represents k a x)
    (lower : 3329 ≤ k + k := by decide) (upper : k + k ≤ 32768 := by decide) :
    Represents (k+k) (single lazyOp s a) (s.inverse x) := by
  have hloop := refine_loop (k := k) (l := k+k) s (lazyOp s) s.inverseOp
    (fun _ hb _ _ hp => lazy_pair s hb lower upper hp) h
  rwa [Stage.loop_eq_layer] at hloop

theorem short_bound (x : Poly) :
    Represents 26632 (inverseShort lazyOp (load x))
      (Stage.l8.inverse (Stage.l4.inverse (Stage.l2.inverse x))) := by
  rw [inverseShort_eq]
  exact lazy_stage .l8 (lazy_stage .l4 (lazy_stage .l2 (initial x)))

theorem midpoint {k : Nat} {a : Lanes} {x : Poly} (h : Represents k a x) :
    Represents 1665 (a.map barrett) x := by
  intro i hi
  rw [read_map _ _ hi]
  exact ⟨Nat.lt_succ_of_le (barrett_range _), (barrett_residue _).trans (h i hi).2⟩

/-- The long group starts at 1665, so four doublings fit in a signed lane. -/
theorem long_bound (x : Poly) :
    Represents 26640
      (inverseLong lazyOp ((inverseShort lazyOp (load x)).map barrett))
      (runInverse schedule x) := by
  rw [inverseLong_eq]
  have h := midpoint (short_bound x)
  exact lazy_stage .l128 (lazy_stage .l64 (lazy_stage .l32 (lazy_stage .l16 h)))

theorem inverse_correct (x : Poly) : inverse (load x) = load (intt x) := by
  apply buffer_ext
  intro i hi
  conv => rhs; unfold load
  rw [inverse, read_map _ _ hi, read_map _ _ hi, intt, scale, read_map _ _ hi]
  have h := rep_mulConst (long_bound x i hi) invScale
  have := h.1
  rw [canonicalize_exact _ (by omega), h.2, scale_checked.1, Lean.Grind.CommSemiring.mul_comm]

theorem inverse_portable (x : Poly) : inverse (load x) = Machine.inverse (load x) := by
  rw [inverse_correct, Machine.inverse_correct]

theorem roundtrip (x : Poly) : inverse (forward (load x)) = load x := by
  rw [forward_portable, Machine.forward_correct, inverse_correct, intt_ntt]

end MlKem.AVX2
