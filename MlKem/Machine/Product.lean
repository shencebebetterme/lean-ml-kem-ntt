import MlKem.Machine.Accumulator
import MlKem.Machine.Transform
import MlKem.Product

/-!
Prepared right operand and deferred Montgomery reduction, following
ml-kem/src/algebra/montgomery.rs. The loop proof covers K = 1, 2, 3, 4.
-/

namespace MlKem.Machine

structure Prepared where
  b0 : I16
  b1 : I16
  b1Gamma : I16

def prepare (g : F) (b : I16 × I16) : Prepared :=
  ⟨mulConst b.1 65536, mulConst b.2 65536, mulConst b.2 (g * 65536)⟩

def term (a : I16 × I16) (b : Prepared) : I32 × I32 :=
  (wideMul a.1 b.b0 + wideMul a.2 b.b1Gamma,
   wideMul a.1 b.b1 + wideMul a.2 b.b0)

def addPair {α : Type} [Add α] (u v : α × α) : α × α := (u.1 + v.1, u.2 + v.2)

def PairAcc (n : Nat) (a : I32 × I32) (x : F × F) := Acc n a.1 x.1 ∧ Acc n a.2 x.2

theorem pair_add {m n : Nat} {a b : I32 × I32} {x y : F × F}
    (ha : PairAcc m a x) (hb : PairAcc n b y) (hc : m + n ≤ 8) :
    PairAcc (m+n) (addPair a b) (addPair x y) :=
  ⟨acc_add ha.1 hb.1 hc, acc_add ha.2 hb.2 hc⟩

theorem term_correct (g : F) {a b : I16 × I16} {x y : F × F}
    (ha : PairRep 3329 a x) (hb : PairRep 3329 b y) :
    PairAcc 2 (term a (prepare g b)) (baseMul g x y) := by
  have b0 := rep_mulConst hb.1 65536
  have b1 := rep_mulConst hb.2 65536
  have b1g := rep_mulConst hb.2 (g * 65536)
  rw [show y.2 * (g * 65536) = (y.2 * g) * 65536 by grind] at b1g
  have he := acc_add (acc_one ha.1 b0) (acc_one ha.2 b1g) (by decide)
  rw [show x.2 * (y.2 * g) = g * x.2 * y.2 by grind] at he
  have ho := acc_add (acc_one ha.1 b1) (acc_one ha.2 b0) (by decide)
  simp only [PairAcc, term, prepare, baseMul]
  exact ⟨he, ho⟩

def accumStep (i : Nat) (v : I32 × I32) (p : Lanes × Lanes) :=
  addPair v (term (coord p.1 i) (prepare (baseFactor i) (coord p.2 i)))

def specStep (i : Nat) (v : F × F) (p : Poly × Poly) :=
  addPair v (baseMul (gamma i) (coord p.1 i) (coord p.2 i))

def loadPair (p : Poly × Poly) := (load p.1, load p.2)

theorem coord_rep (x : Poly) {i : Nat} (hi : i < 128) :
    PairRep 3329 (coord (load x) i) (coord x i) :=
  ⟨initial x _ (by omega), initial x _ (by omega)⟩

/-- The accumulator represents R times the field sum until the last step. -/
theorem accum_invariant (ps : List (Poly × Poly)) {i : Nat} (hi : i < 128)
    {n : Nat} {v : I32 × I32} {w : F × F} (h : PairAcc n v w)
    (hc : n + 2 * ps.length ≤ 8) :
    PairAcc (n + 2 * ps.length)
      ((ps.map loadPair).foldl (accumStep i) v) (ps.foldl (specStep i) w) := by
  induction ps generalizing v w n with
  | nil => simpa using h
  | cons p ps ih =>
    rw [List.length_cons] at hc
    have ht := term_correct (gamma i) (coord_rep p.1 hi) (coord_rep p.2 hi)
    have hh : PairAcc (n+2) (accumStep i v (loadPair p)) (specStep i w p) := by
      rw [accumStep, baseFactor_correct hi]
      exact pair_add h ht (by omega)
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, List.length_cons,
      show n + 2 * (ps.length + 1) = n + 2 + 2 * ps.length by omega]
    exact ih hh (by omega)

def accumulate (ps : List (Lanes × Lanes)) : Lanes :=
  assemble fun i => Prod.map finish finish (ps.foldl (accumStep i) (0,0))

def sumNTT (ps : List (Poly × Poly)) : Poly :=
  assemble fun i => ps.foldl (specStep i) (0,0)

theorem accumulate_correct (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    accumulate (ps.map loadPair) = load (sumNTT ps) := by
  apply coord_ext
  intro i hi
  rw [accumulate, assemble_coord _ hi, load, coord_map _ _ hi, sumNTT, assemble_coord _ hi]
  have hc : 0 + 2 * ps.length ≤ 8 := by omega
  have hz : PairAcc 0 (0,0) (0,0) := ⟨acc_zero, acc_zero⟩
  have h := accum_invariant ps hi hz hc
  exact Prod.ext (finish_correct h.1 hc) (finish_correct h.2 hc)

def multiply (a b : Lanes) := accumulate [(a,b)]

theorem multiply_correct (a b : Poly) :
    multiply (load a) (load b) = load (multiplyNTTs a b) := by
  have he := accumulate_correct [(a,b)] (by simp)
  have hs : sumNTT [(a,b)] = multiplyNTTs a b := by
    apply coord_ext
    intro i hi
    rw [sumNTT, assemble_coord _ hi, multiplyNTTs, assemble_coord _ hi]
    simp only [List.foldl_cons, List.foldl_nil, specStep, addPair]
    apply Prod.ext <;> simp only <;> grind
  rw [hs] at he
  exact he

/-- End-to-end coefficient theorem, with all computational steps on bit-vectors. -/
theorem product_correct (a b : Poly) :
    inverse (multiply (forward (load a)) (forward (load b))) = load (schoolbook a b) := by
  rw [forward_correct, forward_correct, multiply_correct, inverse_correct, MlKem.product_correct]

end MlKem.Machine
