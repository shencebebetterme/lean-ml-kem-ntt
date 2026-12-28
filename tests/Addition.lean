import MlKem.Object.Addition

/-! Keep a structural error separate from a decodable but changed expression. -/
open MlKem MlKem.Machine MlKem.Object CryptoAutomation.Symbolic

private def byte (row pos value : Nat) :=
  Image.addition.modify row fun r => {r with code := r.code.set pos value}

private def check (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError s!"failed addition control {label}")
  IO.println s!"addition · {label}"

private def changes (rows : List Raw) (expected : List Nat) (label : String) : IO Unit := do
  let some p := rows.mapM Addition.one | throw (IO.userError s!"{label} must decode")
  let s := Addition.input (Vector.replicate 256 7) (Vector.replicate 256 11) (fun _ _ => 0)
  let out := Replay.execute 8 Canonical.algebra s p
  let diff := (List.range 256).filter fun i => out.read (80+i/8) (i%8) != (18 - 3329)
  check (Addition.layout.scan [] p && !Addition.check p && diff == expected) label

def main : IO Unit := do
  check ((byte 0 3 0x07).mapM Addition.one).isNone "unexpected input base"
  check ((byte 1 4 0x08).mapM Addition.one).isNone "misaligned input offset"
  check ((byte 9 4 0x20).mapM Addition.one).isNone "changed stack base"
  changes (byte 0 3 0x02) (List.range 8) "reading the second operand twice changes words 0..7"
  let shifted := Image.addition.modify 6 fun r => {r with data := r.data.set 0 62208}
  changes shifted ((List.range 32).map (8*·)) "edited constant changes every eighth word"
