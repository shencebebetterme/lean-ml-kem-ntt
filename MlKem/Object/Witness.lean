import MlKem.Object.Canonical
import MlKem.Object.Execute
import MlKem.Object.Generated
import MlKem.Object.Rules

/-!
A deliberately edited copy of one 16-bit table entry. The companion
low-product constant remains unchanged. These local facts explain the
executable regression experiment in Witness.lean.
-/
namespace MlKem.Object.Witness
open Machine CryptoAutomation.Symbolic

def edited : Image :=
  {Image.inverse with setup := Image.inverse.setup.modify 1 fun row =>
    {row with data := row.data.modify 0 (· + 1)}}

theorem selected_word :
    ((Image.inverse.setup[1]?.map Raw.data).bind (·[0]?)) = some 1628 ∧
    ((edited.setup[1]?.map Raw.data).bind (·[0]?)) = some 1629 := by decide +kernel

theorem unit_differences : ∀ x ∈ ([-1,0,1] : List I16), mulHi x 1628 = mulHi x 1629 := by
  crypto_table

/-- Minimality is for a nonnegative operand of this one signed high multiply. -/
theorem first_change :
    (∀ i, i < 161 → mulHi (BitVec.ofNat 16 i) 1628 = mulHi (BitVec.ofNat 16 i) 1629) ∧
    mulHi 161 1628 = 3 ∧ mulHi 161 1629 = 4 := by
  constructor
  · crypto_table
  · decide +kernel

def execute (p : List Instr) (inv : Bool) (input : Lanes) : Lanes :=
  Canonical.execute (runWords inv p input (fun _ _ => 0)) (fun _ _ => 0)

def mismatches (p : List Instr) (inv : Bool) : List Nat :=
  let s := Replay.execute 16 (rules inv).algebra (names inv) p
  (List.range 256).filter fun i => observe inv s.read i != some (.cell (finish inv) i)

def differences (a b : Lanes) : List Nat :=
  (List.range 256).filter fun i => read a i != read b i

def spike (j coeff : Nat) : Lanes :=
  Vector.ofFn fun i => if i.val == j then BitVec.ofNat 16 coeff else 0

end MlKem.Object.Witness
