import MlKem.Object.Generated
import MlKem.Object.ProductData
import MlKem.Object.AdditionData

/-!
Send the values of the Lean declarations to the independent Rust reader.
One line per instruction. The Rust side derives the addresses and lengths.
-/
open MlKem.Object

private def flatten (p : Image) := p.init ++ p.setup ++ p.body ++ p.latch ++ p.exit

private def row (cells : List Nat) := String.intercalate "," (cells.map toString)

def main : IO Unit := do
  for (name, program) in [("forward", flatten Image.forward), ("inverse", flatten Image.inverse),
      ("canonical", Image.canonical), ("prepare", Image.prepare), ("accumulate", Image.accumulate),
      ("addition", Image.addition)] do
    for r in program do
      IO.println s!"{name}\t{row r.code}\t{row r.data}"
