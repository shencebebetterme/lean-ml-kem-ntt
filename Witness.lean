import Lean.Data.Json
import MlKem.Object.Witness

/-! Run a one-word counterexample on two copies of the inverse object model. -/
open Lean MlKem Machine MlKem.Object MlKem.Object.Witness

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--json"] do
    throw (IO.userError "usage: lake exe witness [--json]")
  let some original := Image.inverse.decode true | throw (IO.userError "invalid inverse core")
  let some modified := edited.decode true | throw (IO.userError "invalid edited core")
  unless (mismatches original true).isEmpty do
    throw (IO.userError "baseline symbolic mismatch")
  let bad := mismatches modified true
  let mut matched := 0
  for i in [:256] do
    let x := spike i 1
    unless execute original true x == execute modified true x do
      throw (IO.userError s!"unexpected difference on unit vector {i}")
    matched := matched + 1
  let x := spike 2 161
  let before := execute original true x
  let after := execute modified true x
  let changed := differences before after
  unless matched == 256 && bad == changed && changed.length == 64 && changed.head? == some 2 do
    throw (IO.userError "unexpected counterexample or certificate")
  let a := (read before 2).toNat
  let b := (read after 2).toNat
  if args == ["--json"] then
    IO.println <| Json.compress <| Json.mkObj [
      ("basis", toJson matched), ("changed", toJson changed),
      ("original", toJson (before.toList.map (·.toNat))),
      ("edited", toJson (after.toList.map (·.toNat)))]
  else
    IO.println "ML-KEM · inverse AVX2 core · one edited table word"
    IO.println "  1628 → 1629    local copy, same code and companion table"
    IO.println s!"  {matched}/256        unit inputs gave identical output vectors"
    IO.println s!"  {bad.length}/256         symbolic outputs lost their proof"
    IO.println s!"  {changed.length}/256         coefficients changed on 161 · X²"
    IO.println s!"  output[2]      {a} → {b}"
