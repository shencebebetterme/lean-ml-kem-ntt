import MlKem.Object.Generated
import MlKem.Object.ProductData
import MlKem.Object.AdditionData
import MlKem.Object.EncoderCode

/-!
Send the values of the Lean declarations to the independent Rust reader.
One line per instruction. The Rust side derives the addresses and lengths.
-/
open MlKem.Object

private def flatten (p : Image) := p.init ++ p.setup ++ p.body ++ p.latch ++ p.exit

private def row (cells : List Nat) := String.intercalate "," (cells.map toString)

private def emit (name : String) (rows : Encoder.Code) : IO Unit := do
  for bytes in rows do IO.println s!"{name}\t{row bytes}\t"

def main (args : List String) : IO Unit := do
  let linked := args == ["--linked"]
  unless args.isEmpty || linked do throw (IO.userError "expected --linked")
  for (name, program) in [("forward", flatten Image.forward), ("inverse", flatten Image.inverse),
      ("canonical", Image.canonical), ("prepare", Image.prepare), ("accumulate", Image.accumulate),
      ("addition", Image.addition)] do
    if !linked || name != "inverse" then
      for r in program do
        IO.println s!"{name}\t{row r.code}\t{row r.data}"
  if linked then
    for k in [2,3,4] do
      for i in [0:k] do emit "encode" (Encoder.interval k i)
      emit "rho" (Encoder.suffix k)
