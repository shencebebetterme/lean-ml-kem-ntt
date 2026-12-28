import MlKem.Object.Edited

/-! A kernel-checked concrete regression on the complete edited inverse. -/
namespace MlKem.Object.Witness
open Machine CryptoAutomation.Symbolic

namespace Sample

open CryptoAutomation.Symbolic.Replay

abbrev View := Nat → I16

/-- Bound list indexing during kernel reduction by caching rows of 16.
No word is obtained from an oracle or injected as a proof assumption. -/
def share (f : View) : View :=
  let blocks := cache 16 fun b => cache 16 fun j => f (16*b+j)
  fun i => (blocks.get (i/16)).get (i%16)

theorem share_eq (f : View) : share f = f := by
  funext i
  simp only [share, get_cache, Nat.div_add_mod]

def advance (r : Round) (f : View) (i : Nat) : I16 :=
  if i < 256 then
    match r with
    | .stage s =>
      let b := s.block i
      let p := (f (s.lo b (s.offset i)), f (s.hi b (s.offset i)))
      let y := AVX2.lazyOp s b p
      if i % s.span < s.len then y.1 else y.2
    | .reduce => barrett (f i)
    | .scale => mulConst (f i) invScale
  else default

theorem advance_eq (r : Round) (x : Lanes) :
    advance r (read x) = read (perform true x r) := by
  funext i
  unfold advance
  split
  next h =>
    cases r with
    | stage s =>
      conv => rhs; rw [perform, Stage.layer, read_get _ h, Vector.getElem_ofFn]
      rfl
    | reduce | scale => rw [perform, read_map _ _ h]
  next h => simp [read, h]

def initial : View := fun i => if i == 2 then 161 else 0

theorem initial_eq : initial = read (spike 2 161) := by
  funext i
  by_cases h : i < 256
  · simp [initial, spike, read_get _ h]
  · have e : i ≠ 2 := by omega
    simp [initial, read, h, e]
    rfl

def sample (changed : Bool) : Nat → View
  | 0 => initial
  | 1 => share fun i => if changed && i == 2 then replacement (spike 2 161)
                          else advance (next true 0) initial i
  | n+2 => share (advance (next true (n+1)) (sample changed (n+1)))

theorem sample_eq (changed : Bool) (n : Nat) :
    sample changed n =
      read (if changed then altered (spike 2 161) n else target true (spike 2 161) n) := by
  induction n with
  | zero => cases changed <;> exact initial_eq
  | succ n ih =>
    cases n with
    | zero =>
      rw [sample, share_eq, initial_eq]
      funext i
      rw [advance_eq]
      cases changed with
      | false => rfl
      | true =>
        simp only [Bool.true_and, beq_iff_eq, ite_true, altered]
        by_cases h : i < 256
        · rw [read_get _ h, read_get _ h, Vector.getElem_set]
          simp [eq_comm, target]
        · have e : i ≠ 2 := by omega
          simp [read, e, h]
    | succ n =>
      rw [sample, share_eq, ih, advance_eq]
      cases changed <;> rfl

def result (f : View) : View := fun i => canonicalize (f i)
def changedAt (x y : View) := (List.range 256).filter fun i => x i != y i

def claim : Prop :=
  let a := result (sample false 9)
  let b := result (sample true 9)
  a 2 = 1617 ∧ b 2 = 1591 ∧ changedAt a b = (List.range 64).map (fun j => 4*j+2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem observed : claim := by
  unfold claim
  decide +kernel

/-- Extract only the observable words of the two final vectors. -/
theorem result_eq (changed : Bool) :
    result (sample changed 9) = read (if changed then modified (spike 2 161)
      else Object.inverse (spike 2 161)) := by
  rw [sample_eq, modified_eq, Object.inverse, transform_eq]
  funext i
  by_cases h : i < 256
  · cases changed <;> exact (read_map _ _ h).symm
  · simp [result, read, h]
    rfl

end Sample

/-- The actual decoded programs diverge at exactly these positions, with
the indicated concrete words at the first affected coordinate. -/
theorem separates :
    let x := spike 2 161
    read (Object.inverse x) 2 = 1617 ∧ read (modified x) 2 = 1591 ∧
    differences (Object.inverse x) (modified x) = (List.range 64).map (fun j => 4*j+2) := by
  have h := Sample.observed
  unfold Sample.claim at h
  rw [Sample.result_eq, Sample.result_eq] at h
  exact h

end MlKem.Object.Witness
