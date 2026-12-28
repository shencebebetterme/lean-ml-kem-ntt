import CryptoAutomation.Replay
import MlKem.Object.Generated
import MlKem.Object.Rules

/-!
The full object check is a closed computation. Partition the outputs by
parity to limit peak memory, leaving the coefficient values symbolic.
Each theorem uses kernel reduction. The VM is used only for diagnostics.
-/
namespace MlKem.Object
open CryptoAutomation.Symbolic

set_option maxRecDepth 16384
set_option maxHeartbeats 40000000
set_option Elab.async false

def image (inv : Bool) : Image := if inv then Image.inverse else Image.forward

theorem decoded (inv : Bool) : ((image inv).decode inv).isSome = true := by
  cases inv <;> decide +kernel

def program (inv : Bool) : List Instr := ((image inv).decode inv).get (decoded inv)

theorem write_counts : (program false).length = 652 ∧ (program true).length = 734 := by
  decide +kernel

def simulate (inv : Bool) (p : List Instr) :=
  Replay.execute 16 (rules inv).algebra (names inv) p

def agrees (inv : Bool) (state : Replay.State Tree) (i : Nat) :=
  observe inv state.read i == some (.cell (finish inv) i)

def check (inv : Bool) (parity : Nat) : Bool :=
  let state := simulate inv (program inv)
  (List.range 128).all fun j => agrees inv state (2*j + parity)

theorem forward_even : check false 0 = true := by decide +kernel
theorem forward_odd : check false 1 = true := by decide +kernel
theorem inverse_even : check true 0 = true := by decide +kernel
theorem inverse_odd : check true 1 = true := by decide +kernel

theorem checked (inv : Bool) (i : Nat) (hi : i < 256) :
    run (rules inv).algebra (names inv) (program inv) (base inv + i/16) (i%16) =
      .ref (.cell (finish inv) i) := by
  have h : check inv (i%2) = true := by
    have hmod : i%2 = 0 ∨ i%2 = 1 := by omega
    cases inv <;> rcases hmod with h | h <;> rw [h]
    · exact forward_even
    · exact forward_odd
    · exact inverse_even
    · exact inverse_odd
  have ht := List.all_eq_true.mp h (i/2) (List.mem_range.mpr (by omega))
  rw [show 2*(i/2) + i%2 = i by omega] at ht
  unfold agrees simulate at ht
  rw [beq_iff_eq, Replay.read_execute] at ht
  exact Term.name?_eq.mp ht

end MlKem.Object
