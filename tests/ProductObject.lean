import MlKem.Object.Refinement

/-!
Local, synthetic edits to the three product-related intervals. Separate a
malformed encoding from a valid instruction with the wrong expression.
-/
open MlKem MlKem.Machine MlKem.Object CryptoAutomation.Symbolic

private def byte (rows : List Raw) (row pos value : Nat) :=
  rows.modify row fun r => {r with code := r.code.set pos value}

private def data (rows : List Raw) (row pos : Nat) :=
  rows.modify row fun r => {r with data := r.data.modify pos (· + 1)}

private def expect (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError s!"failed product control {msg}")
  IO.println msg

private def signEdit (rows : List Raw) (x : I16) (expected : Nat) : IO Unit := do
  let some p := Canonical.decode rows | throw (IO.userError "sign edit must decode")
  let input := Canonical.input (Vector.replicate 256 x) (fun _ _ => 0)
  let out := Replay.execute 8 Canonical.algebra input p
  let changed := (List.range 256).filter fun i =>
    out.read (48+i/8) (i%8) != canonicalize x
  expect (Canonical.layout.scan [] p && !Canonical.check p && changed.length == expected)
    s!"SSE2 edit · {expected} concrete differences"

private def preparedEdit (rows : List Raw) : IO Unit := do
  let some p := Prepare.decode rows | throw (IO.userError "prepare edit must decode")
  let x : Lanes := Vector.replicate 256 32768
  let out := Replay.execute 16 words (Prepare.input x (fun _ _ => 0)) p
  let original := Prepare.execute x (fun _ _ => 0)
  let mut changes := 0
  for h : i in [:128] do
    if original[i].b1Gamma != out.read (48+i/16) (i%16) then changes := changes+1
  expect (Prepare.layout.scan [] p && !Prepare.check p && changes == 1)
    "prepare · one changed factor and one changed prepared word"

private def macEdit (rows : List Raw) (update : Bool) (label : String) : IO Unit := do
  let some p := Mac.decode rows | throw (IO.userError s!"{label} must decode")
  expect (Mac.safe p && Mac.checkInit p.init && Mac.checkStep p.step == !update &&
    Mac.checkFinish p.finish == update) label

def main : IO Unit := do
  let c := Image.canonical
  expect (Canonical.decode (byte c 97 4 0x90)).isNone "pointer overlaps sign mask"
  expect (Canonical.decode (byte c 1 4 0x11)).isNone "unaligned input block"
  signEdit (data c 99 0) (-1) 32
  signEdit (byte c 4 5 14) 16384 8

  let p := Image.prepare
  expect (Prepare.decode (byte p 36 2 0x60)).isNone "wrong preparation back edge"
  expect (Prepare.decode (data p 0 0)).isNone "byte shuffle splits a word"
  expect (Prepare.decode (byte p 9 3 0xc5)).isNone "write to the fixed shuffle mask"
  preparedEdit (data p 4 0)

  let a := Image.accumulate
  expect (Mac.decode (byte a 36 2 190)).isNone "wrong empty-iterator target"
  expect (Mac.decode (byte a 65 3 16)).isNone "wrong inner loop step"
  expect (Mac.decode (byte a 69 3 1)).isNone "wrong prepared stride"
  expect (Mac.decode (byte a 106 1 0xaf)).isNone "wrong reduction back edge"
  macEdit (byte a 49 6 0xaa) true "swapped input halfwords"
  macEdit (byte a 52 7 0xff) true "read second prepared stream as first"
  macEdit (data a 89 1) false "changed dword constant"
  macEdit (byte a 102 5 0x55) false "swapped output halfwords"
