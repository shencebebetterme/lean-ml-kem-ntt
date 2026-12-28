import MlKem.Object.Key

/-! Local encoder controls, from the instruction back edge to the struct layout. -/
open MlKem MlKem.Machine MlKem.Object.Encoder

private def check (b : Bool) (label : String) : IO Unit := do
  unless b do throw (IO.userError s!"failed packing control {label}")
  IO.println s!"encode · {label}"

private def rows (i : Fin 2) : Lanes :=
  Vector.replicate 256 (if i.val == 0 then 31 else 15)

def main : IO Unit := do
  let input := image rows (Vector.replicate 32 85) (fun _ => 170)
  let p := expected 2 0
  let run := fun q => execute 2 0 input (code 2 0 q)
  let some good := run p | throw (IO.userError "missing baseline")
  check (good == PublicKey.encode (rows 0)) "exact row with nonzero padding"
  let jump := (interval 2 0).modify 21 (·.set 1 0xb4)
  check (decode 2 0 jump).isNone "wrong back edge"
  let suffixEdit := (suffix 3).modify 2 (·.set 4 0x20)
  check (decodeTail suffixEdit).isNone "second load misses half of rho"
  check (run {p with a := {p.a with high := 9}}).isNone "overlapping output stores"
  check (run {p with stop := 390}).isNone "loop cannot finish in 64 iterations"
  check ((run {p with stop := 378}).map List.length == some 378) "early stop loses six bytes"
  check (run {p with input := p.input+512} == some (PublicKey.encode (rows 1)))
    "edited LEA selects the adjacent row"
  let some changed := run {p with b := {p.b with right := 5}}
    | throw (IO.userError "shift edit failed to execute")
  let diff := (List.range 384).filter fun i => good[i]? != changed[i]?
  check (diff == (List.range 64).map fun i => 6*i+5) "wrong shift changes byte 5 of each iteration"
