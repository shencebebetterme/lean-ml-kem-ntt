import MlKem.Source.Generated
import MlKem.AVX2.Trace

/-!
Connect the generated AVX2 program to the independently specified lane maps.
The program returns both the final physical words and all seven snapshots.
-/
namespace MlKem.Source.Simd
open Machine AVX2

set_option maxHeartbeats 1200000 in
theorem origins : ∀ i, i < 256 →
    origin swap_halves i = some (halves i) ∧
    origin swap_quarters i = some (quarters i) ∧
    origin split_eighths i = some (split i) ∧
    origin join_eighths i = some (join i) := by
  crypto_table

theorem halves_eq (x : Lanes) : rearrange swap_halves x = permute halves x :=
  rearrange_eq _ _ (fun i h => (origins i h).1) x

theorem quarters_eq (x : Lanes) : rearrange swap_quarters x = permute quarters x :=
  rearrange_eq _ _ (fun i h => (origins i h).2.1) x

theorem split_eq (x : Lanes) : rearrange split_eighths x = permute split x :=
  rearrange_eq _ _ (fun i h => (origins i h).2.2.1) x

theorem join_eq (x : Lanes) : rearrange join_eighths x = permute join x :=
  rearrange_eq _ _ (fun i h => (origins i h).2.2.2) x

def forwardOp (s : Stage) (b : Nat) (p : I16 × I16) :=
  butterfly p.1 p.2 (twiddle (s.fwdIndex b))

def inverseOp (s : Stage) (b : Nat) (p : I16 × I16) :=
  inverse_butterfly p.1 p.2 (twiddle (s.invIndex b))

theorem reduce_eq : reduce = barrett := rfl
theorem forwardOp_eq : forwardOp = Machine.forwardOp := rfl
theorem inverseOp_eq : inverseOp = AVX2.lazyOp := rfl

private theorem forward_fn (s : Stage) :
    forwardOp s = fun b p => butterfly p.1 p.2 (twiddle (s.fwdIndex b)) := rfl

private theorem inverse_fn (s : Stage) :
    inverseOp s = fun b p => inverse_butterfly p.1 p.2 (twiddle (s.invIndex b)) := rfl

-- Compare programs while routing and arithmetic remain opaque. If a
-- selector or table changes, the failed goal still shows the stage names.
private theorem trace_seven (a b c d e f g : Lanes) :
    ((((((#[].push a).push b).push c).push d).push e).push f).push g = #[a,b,c,d,e,f,g] := rfl

theorem forwardProgram_eq (x : Lanes) :
    forwardProgram x = ⟨forwardShort forwardOp (forwardLong forwardOp x),
      (captureForward forwardOp x).toArray⟩ := by
  simp only [forwardProgram, shuffle, layer, halves_eq, quarters_eq, split_eq, join_eq,
    forwardShort, forwardLong, captureForward, forward_fn, trace_seven, Stage.fwdIndex, Stage.blocks,
    Stage.len, packed8, Bool.false_eq_true, ite_false, Nat.reduceDiv, Nat.reduceAdd]

theorem inverseProgram_eq (x : Lanes) :
    inverseProgram x = ⟨inverseLong inverseOp ((inverseShort inverseOp x).map reduce),
      (captureInverse inverseOp reduce x).toArray⟩ := by
  simp only [inverseProgram, shuffle, layer, centerLanes, halves_eq, quarters_eq, split_eq, join_eq,
    inverseShort, inverseLong, captureInverse, inverse_fn, trace_seven, Stage.invIndex, Stage.blocks,
    Stage.len, packed8, ite_true, Nat.reduceDiv, Nat.reduceMul, Nat.reduceSub]

end MlKem.Source.Simd
