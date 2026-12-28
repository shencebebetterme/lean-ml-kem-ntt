import CryptoAutomation.Replay
import MlKem.Object.Decode

namespace MlKem.Object
open Machine CryptoAutomation.Symbolic

/-- Memory after the input copy. Every other register and spill slot
has an arbitrary initial value. -/
def initial (inv : Bool) (x : Lanes) (other : File I16) : File I16 := fun i j =>
  let b := base inv
  if b ≤ i ∧ i < b+16 ∧ j < 16 then read x ((i-b)*16+j) else other i j

/-- Execute the decoded writes on words. Keep the state so the runtime
checker reuses the same computed rows across all 256 output positions. -/
def runWords (inv : Bool) (p : List Instr) (x : Lanes) (other : File I16) : Lanes :=
  let result := Replay.execute 16 words (initial inv x other) p
  Vector.ofFn fun i => result.read (base inv + i.val/16) (i.val%16)

end MlKem.Object
