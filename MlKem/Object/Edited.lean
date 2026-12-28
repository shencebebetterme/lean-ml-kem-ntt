import MlKem.Object.Witness
import MlKem.Object.Refinement

/-!
A second certificate for the deliberately modified table. One of the
sixteen lanes in the first high multiply uses 1629 in place of 1628.
The unchanged low product still uses the original companion. All later
steps and the output layout are checked against the very same bytes.
-/
namespace MlKem.Object.Witness
open Machine CryptoAutomation.Symbolic

def difference (x : Lanes) := read x 2 - read x 0

def replacement (x : Lanes) :=
  mulHi (difference x) 1629 - mulHi (difference x * (1628 * qinv)) 3329

/-- Just one cell in the first mathematical layer is different. The
later layers apply to the modified state, not to the original one. -/
def altered (x : Lanes) : Nat → Lanes
  | 0 => x
  | 1 => (target true x 1).set 2 (replacement x)
  | n+2 => perform true (altered x (n+1)) (next true (n+1))

def special : Tree :=
  let diff := Term.bin Op.sub (.ref (Key.cell 0 2)) (.ref (Key.cell 0 0))
  .bin .sub (.bin .high diff (.lit 1629))
    (.bin .high (.bin .low diff (.lit ((1628 : I16)*qinv).toNat)) (.lit 3329))

def altRules : Rules Key Nat Op :=
  { rules true with expand := fun k => if k == .cell 1 2 then special else expand true k }

def meaning (x : Lanes) (other : File I16) : Key → I16
  | .cell n i => read (altered x n) i
  | .scratch i j => other i j

private theorem round (x : Lanes) (other : File I16) (n i : Nat) (hi : i < 256) (r : Round) :
    (expandRound true n i r).eval words (meaning x other) =
      read (perform true (altered x n) r) i := by
  cases r with
  | stage s =>
    simp only [expandRound, expandPair, perform, Stage.layer, read_get _ hi,
      Vector.getElem_ofFn, ite_true, Stage.pairAt, AVX2.lazyOp]
    split <;> simp only [butterfly_eval, Term.eval] <;> rfl
  | reduce =>
    rw [perform, read_map _ _ hi]
    exact add_negative _
  | scale =>
    rw [perform, read_map _ _ hi]
    exact shift_scale _

theorem alt_valid (x : Lanes) (other : File I16) :
    altRules.Valid words (meaning x other) where
  comm := (valid true x other).comm
  meaning := by
    intro k
    change (if k == .cell 1 2 then special else expand true k).eval words _ = _
    split
    next hk =>
      rw [beq_iff_eq] at hk
      subst k
      conv => rhs; rw [meaning, altered, read_get _ (by decide), Vector.getElem_set_self]
      rfl
    next hk =>
      rw [beq_iff_eq] at hk
      cases k with
      | scratch => rfl
      | cell n i =>
        cases n with
        | zero => rfl
        | succ n =>
          rw [expand]
          split
          next hi =>
            rw [round _ _ _ _ hi]
            cases n with
            | zero =>
              have ne : 2 ≠ i := by intro e; subst i; exact hk rfl
              conv => rhs; rw [meaning, altered, read_get _ hi, Vector.getElem_set_ne _ hi ne]
              rw [read_get _ hi]
              rfl
            | succ n => rfl
          · rfl

set_option maxRecDepth 4096 in
theorem quiet (x : Lanes) (same : mulHi (difference x) 1628 = mulHi (difference x) 1629)
    (n : Nat) : altered x n = target true x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      have val : replacement x = (target true x 1)[2] := by
        rw [replacement, ← same, target, next, perform, Stage.layer, Vector.getElem_ofFn]
        rfl
      rw [altered, val, Vector.set_getElem_self]
    | succ n => exact congrArg (fun a => perform true a (next true (n+1))) ih

theorem quiet_unit (j : Nat) (n : Nat) :
    altered (spike j 1) n = target true (spike j 1) n := by
  apply quiet
  apply unit_differences
  rw [difference, spike, read_get _ (by decide), read_get _ (by decide),
    Vector.getElem_ofFn, Vector.getElem_ofFn]
  split <;> split <;> decide

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000
set_option Elab.async false

theorem edit_decoded : (edited.decode true).isSome := by decide +kernel
def editProgram := (edited.decode true).get edit_decoded

def altCheck (parity : Nat) : Bool :=
  let state := Replay.execute 16 altRules.algebra (names true) editProgram
  (List.range 128).all fun j => agrees true state (2*j + parity)

theorem edit_even : altCheck 0 = true := by decide +kernel
theorem edit_odd : altCheck 1 = true := by decide +kernel

theorem edit_checked (i : Nat) (hi : i < 256) :
    run altRules.algebra (names true) editProgram (base true+i/16) (i%16) =
      .ref (.cell (finish true) i) := by
  have h : altCheck (i%2) = true := by
    have hmod : i%2 = 0 ∨ i%2 = 1 := by omega
    rcases hmod with h | h <;> rw [h]
    · exact edit_even
    · exact edit_odd
  have ht := List.all_eq_true.mp h (i/2) (List.mem_range.mpr (by omega))
  rw [show 2*(i/2) + i%2 = i by omega] at ht
  unfold agrees at ht
  rw [beq_iff_eq, Replay.read_execute] at ht
  exact Term.name?_eq.mp ht

/-- A complete functional refinement of the edited program. This gives
meaning to its outputs even where the original certificate no longer fits. -/
theorem edit_core (x : Lanes) (other : File I16) :
    runWords true editProgram x other = altered x (finish true) := by
  have initial' : mapFile (Term.eval words (meaning x other)) (names true) =
      initial true x other := by
    funext i j
    simp only [mapFile, names, initial]
    split <;> rfl
  apply buffer_ext
  intro i hi
  have h := output_eq (alt_valid x other) (names true) editProgram _ _ _ (edit_checked i hi)
  rw [initial'] at h
  rw [runWords, read_get _ hi, Vector.getElem_ofFn, Replay.read_execute]
  exact h

def modified (x : Lanes) := execute editProgram true x

theorem modified_eq (x : Lanes) :
    modified x = (altered x (finish true)).map canonicalize := by
  rw [modified, execute, Canonical.correct, edit_core]

theorem units (j : Nat) : modified (spike j 1) = Object.inverse (spike j 1) := by
  rw [modified_eq, quiet_unit, Object.inverse, transform_eq]
end MlKem.Object.Witness
