import MlKem.Source.Generated
import MlKem.AVX2.Transform
import MlKem.Machine.Product

/-!
The generated lane expressions, instantiated with the proved constants,
use the actual iteration counts from the Rust wrappers. Structural models
supply the array loop, table lookup and register routing.
-/
namespace MlKem.Source
open Machine

theorem narrow_extended (x : I16) : (x.signExtend 32).setWidth 16 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 32 by omega]

theorem narrow_mul (x y : I16) : (widening_mul x y).setWidth 16 = x * y := by
  unfold widening_mul mul_i16
  rw [BitVec.setWidth_mul _ _ (by decide), narrow_extended, narrow_extended]

theorem barrett_eq (x : I16) : barrett_reduce x = barrett x := by
  unfold barrett_reduce
  simp only [narrow_mul]
  rfl

theorem wide_eq (x : I32) : montgomery_reduce x Q qinv = reduceWide x := rfl

theorem fqmul_eq (a b : I16) : fqmul a b (b * qinv) Q = Machine.fqmul a b := rfl

def canonical (a : I16) := canonicalize a (sign_mask a) Q

theorem canonical_eq : canonical = Machine.canonicalize := rfl

def forwardOp (s : Stage) (b : Nat) (p : I16 × I16) :=
  let z := mont (factor (s.fwdIndex b))
  forwardPair p.1 p.2 z (z * qinv) Q

def inverseOp (s : Stage) (b : Nat) (p : I16 × I16) :=
  let z := mont (factor (s.invIndex b))
  inversePair p.1 p.2 z (z * qinv) Q

theorem forwardOp_eq : forwardOp = Machine.forwardOp := rfl

theorem inverseOp_eq : inverseOp = Machine.inverseOp := by
  funext s b p
  unfold inverseOp inversePair reduce
  simp only [barrett_eq]
  rfl

def run (sched : List (Stage × Nat)) (op : AVX2.Op I16) (x : Lanes) :=
  sched.foldl (fun a step => step.1.loop (op step.1) a (step.1.len * step.2)) x

def forward (x : Lanes) :=
  (run forwardSchedule forwardOp x).map fun a => canonical (barrett_reduce a)

def inverse (x : Lanes) :=
  (run inverseSchedule inverseOp x).map fun a =>
    let z := mont invScale
    canonical (fqmul a z (z * qinv) Q)

theorem forward_eq (x : Lanes) : forward x = Machine.forward x := by
  unfold forward
  rw [forwardOp_eq, canonical_eq, funext barrett_eq]
  rfl

theorem inverse_eq (x : Lanes) : inverse x = Machine.inverse x := by
  unfold inverse
  rw [inverseOp_eq, canonical_eq]
  rfl

theorem forward_direct (x : Poly) : forward (load x) = load (direct x) := by
  rw [forward_eq, Machine.forward_direct]

theorem inverse_correct (x : Poly) : inverse (load x) = load (intt x) := by
  rw [inverse_eq, Machine.inverse_correct]

/-- Rust reads the two left coefficients as u16, while its prepared
right operand is signed. On canonical inputs the extensions agree. -/
theorem unsigned_left (x : MlKem.F) :
    Product.extend_u16 (liftF x) = (liftF x).signExtend 32 := by
  have hm : (liftF x).msb = false := by
    simp [BitVec.msb_eq_toInt, toInt_lift]
  exact (BitVec.signExtend_eq_setWidth_of_msb_false hm).symm

def accumStep (i : Nat) (v : I32 × I32) (p : Lanes × Lanes) : I32 × I32 :=
  let a := coord p.1 i
  let b := coord p.2 i
  let r2 := mont 65536
  let g := mont (baseFactor i * 65536)
  let w := Product.prepare b.1 b.2 r2 (r2 * qinv) g (g * qinv)
  Product.step v.1 v.2 a.1 a.2 w.1 w.2.1 w.2.2

theorem accumStep_eq {i : Nat} (hi : i < 128) (v : I32 × I32) (p : Poly × Poly) :
    accumStep i v (loadPair p) = Machine.accumStep i v (loadPair p) := by
  simp only [accumStep, Machine.accumStep, loadPair, load, coord_map _ _ hi,
    Prod.map, Product.step, unsigned_left]
  rfl

/-- Local agreement on inputs in the image of an encoding suffices. -/
theorem fold_map_eq {α β σ : Type} {encode : α → β} {f g : σ → β → σ}
    (step : ∀ v p, f v (encode p) = g v (encode p)) (ps : List α) (v : σ) :
    (ps.map encode).foldl f v = (ps.map encode).foldl g v := by
  induction ps generalizing v with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, step, ih]

def accumulate (ps : List (Lanes × Lanes)) : Lanes :=
  assemble fun i =>
    let v := ps.foldl (accumStep i) (0,0)
    Prod.map canonical canonical (Product.finish v.1 v.2 qinv)

theorem accumulate_eq (ps : List (Poly × Poly)) :
    accumulate (ps.map loadPair) = Machine.accumulate (ps.map loadPair) := by
  apply coord_ext
  intro i hi
  rw [accumulate, Machine.accumulate, assemble_coord _ hi, assemble_coord _ hi, fold_map_eq (accumStep_eq hi)]
  rfl

theorem accumulate_correct (ps : List (Poly × Poly)) (hk : ps.length ≤ 4) :
    accumulate (ps.map loadPair) = load (sumNTT ps) := by
  rw [accumulate_eq, Machine.accumulate_correct ps hk]

def multiply (a b : Lanes) := accumulate [(a,b)]

theorem multiply_correct (a b : Poly) :
    multiply (load a) (load b) = load (multiplyNTTs a b) := by
  have h : multiply (load a) (load b) = Machine.multiply (load a) (load b) :=
    accumulate_eq [(a,b)]
  rw [h, Machine.multiply_correct]

theorem product_correct (a b : Poly) :
    inverse (multiply (forward (load a)) (forward (load b))) = load (schoolbook a b) := by
  rw [inverse_eq, forward_eq, forward_eq, Machine.forward_correct, Machine.forward_correct,
    multiply_correct, Machine.inverse_correct, MlKem.product_correct]

namespace Simd

def twiddle (i : Nat) : I16 × I16 :=
  let z := mont (factor i)
  (z, z * qinv)

def forwardOp (s : Stage) (b : Nat) (p : I16 × I16) :=
  butterfly p.1 p.2 (twiddle (s.fwdIndex b))

def inverseOp (s : Stage) (b : Nat) (p : I16 × I16) :=
  inverse_butterfly p.1 p.2 (twiddle (s.invIndex b))

theorem reduce_eq : reduce = barrett := rfl
theorem forwardOp_eq : forwardOp = Machine.forwardOp := rfl
theorem inverseOp_eq : inverseOp = AVX2.lazyOp := rfl

def forward (x : Lanes) :=
  (AVX2.forwardShort forwardOp (AVX2.forwardLong forwardOp x)).map
    fun a => canonical (reduce a)

def inverse (x : Lanes) :=
  let midpoint := (AVX2.inverseShort inverseOp x).map reduce
  let scale := mont invScale
  (AVX2.inverseLong inverseOp midpoint).map fun a => canonical (multiply a (scale, scale * qinv))

theorem forward_eq (x : Lanes) : forward x = AVX2.forward x := rfl

theorem inverse_eq (x : Lanes) : inverse x = AVX2.inverse x := rfl

theorem forward_direct (x : Poly) : forward (load x) = load (direct x) := by
  rw [forward_eq, AVX2.forward_direct]

theorem inverse_correct (x : Poly) : inverse (load x) = load (intt x) := by
  rw [inverse_eq, AVX2.inverse_correct]

theorem product_correct (a b : Poly) :
    inverse (Source.multiply (forward (load a)) (forward (load b))) =
      load (schoolbook a b) := by
  rw [forward_eq, forward_eq, AVX2.forward_portable, AVX2.forward_portable,
    Machine.forward_correct, Machine.forward_correct, multiply_correct,
    inverse_correct, MlKem.product_correct]

end Simd
end MlKem.Source
