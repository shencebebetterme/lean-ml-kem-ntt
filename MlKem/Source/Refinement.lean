import CryptoAutomation.Sequence
import MlKem.Source.Network
import MlKem.AVX2.Transform
import MlKem.Machine.Product

/-!
The generated lane expressions, instantiated with the proved constants,
use the actual iteration counts from the Rust wrappers. The AVX2 program
also supplies the shuffles and capture order. Structural models supply the
array loop, table lookup and interpretation of register operations.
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

/-- Check the scalar assignments before instantiating the power table. -/
theorem forwardPair_eq (a b z zq q : I16) :
    forwardPair a b z zq q = (a + fqmul b z zq q, a - fqmul b z zq q) := by rfl

theorem forwardOp_eq : forwardOp = Machine.forwardOp := by
  funext s b p
  unfold forwardOp
  rw [forwardPair_eq]
  rfl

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
  unfold Product.extend_u16 liftF
  apply BitVec.eq_of_toInt_eq
  word_exact

def accumStep (i : Nat) (v : I32 × I32) (p : Lanes × Lanes) : I32 × I32 :=
  let a := coord p.1 i
  let b := coord p.2 i
  let r2 := mont 65536
  let g := mont (baseFactor i * 65536)
  let w := Product.prepare b.1 b.2 r2 (r2 * qinv) g (g * qinv)
  Product.step v.1 v.2 a.1 a.2 w.1 w.2.1 w.2.2

/-- Keep the two cross terms explicit before substituting prepared factors. -/
theorem step_eq (c0 c1 : I32) (a b x y g : I16) :
    Product.step c0 c1 a b x y g =
      (c0 + (Product.extend_u16 a * x.signExtend 32 + Product.extend_u16 b * g.signExtend 32),
       c1 + (Product.extend_u16 a * y.signExtend 32 + Product.extend_u16 b * x.signExtend 32)) := by rfl

theorem accumStep_eq {i : Nat} (hi : i < 128) (v : I32 × I32) (p : Poly × Poly) :
    accumStep i v (loadPair p) = Machine.accumStep i v (loadPair p) := by
  simp only [accumStep, Machine.accumStep, loadPair, load, coord_map _ _ hi,
    Prod.map, step_eq, unsigned_left]
  rfl

def accumulate (ps : List (Lanes × Lanes)) : Lanes :=
  assemble fun i =>
    let v := ps.foldl (accumStep i) (0,0)
    Prod.map canonical canonical (Product.finish v.1 v.2 qinv)

theorem accumulate_eq (ps : List (Poly × Poly)) :
    accumulate (ps.map loadPair) = Machine.accumulate (ps.map loadPair) := by
  apply coord_ext
  intro i hi
  rw [accumulate, Machine.accumulate, assemble_coord _ hi, assemble_coord _ hi, CryptoAutomation.Sequence.fold_map_eq (accumStep_eq hi)]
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

def forward (x : Lanes) :=
  (forwardProgram x).lanes.map fun a => canonical (reduce a)

def inverse (x : Lanes) :=
  let scale := mont invScale
  (inverseProgram x).lanes.map fun a => canonical (multiply a (scale, scale * qinv))

theorem forward_eq (x : Lanes) : forward x = AVX2.forward x := by
  rw [forward, forwardProgram_eq]
  rfl

theorem inverse_eq (x : Lanes) : inverse x = AVX2.inverse x := by
  rw [inverse, inverseProgram_eq]
  rfl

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
