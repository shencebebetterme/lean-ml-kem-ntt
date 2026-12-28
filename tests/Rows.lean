import MlKem.Object.Generated
import MlKem.Object.ProductData
import MlKem.Object.AdditionData
import MlKem.Object.EncoderCode
import MlKem.Object.FrameCode
import MlKem.Object.SseCode

/-!
Send the values of the Lean declarations to the independent Rust reader.
One line per instruction. The Rust side derives the addresses and lengths.
-/
open MlKem.Object

private def flatten (p : Image) := p.init ++ p.setup ++ p.body ++ p.latch ++ p.exit

private def row (cells : List Nat) := String.intercalate "," (cells.map toString)

private def emit (name : String) (rows : Encoder.Code) : IO Unit := do
  for bytes in rows do IO.println s!"{name}\t{row bytes}\t"

private def wrapper (name : String) (rows : Frame.Code) : IO Unit := do
  for r in rows do
    let tag := match r.target with
      | .plain => ""
      | .memcpy => "1"
      | .sign => "2"
    IO.println s!"{name}\t{row r.code}\t{tag}"

def main (args : List String) : IO Unit := do
  let sse := args == ["--linked-sse"]
  let linked := args == ["--linked"] || sse
  unless args.isEmpty || linked do throw (IO.userError "expected --linked or --linked-sse")
  for (name, program) in [("forward", flatten Image.forward), ("inverse", flatten Image.inverse),
      ("canonical", Image.canonical), ("prepare", Image.prepare), ("accumulate", Image.accumulate),
      ("addition", Image.addition)] do
    if !linked || name != "inverse" then
      for r in program do
        IO.println s!"{name}\t{row r.code}\t{row r.data}"
  if linked then
    for k in [2,3,4] do
      for i in [0:k] do
        if sse then
          for r in SsePack.interval k i do IO.println s!"sse\t{row r.code}\t{row r.data}"
        else emit "encode" (Encoder.interval k i)
      emit "rho" (Encoder.suffix k)
  wrapper "forward.entry" (Frame.entry false)
  wrapper "forward.exit" (Frame.finish false)
  if !linked then
    wrapper "inverse.entry" (Frame.entry true)
    wrapper "inverse.exit" (Frame.finish true)
  wrapper "canonical.entry" Frame.signEntry
  wrapper "canonical.exit" Frame.signExit
