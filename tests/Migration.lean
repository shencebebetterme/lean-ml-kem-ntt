import MlKem.Object.Migration

/-! Differential tests for the scalar and SSE2 packing intervals. -/
open MlKem MlKem.Machine MlKem.Object.SsePack
open MlKem.Object.Encoder (Region)

private def check (ok : Bool) (name : String) : IO Unit := do
  unless ok do throw (IO.userError s!"failed migration control {name}")
  IO.println s!"migration · {name}"

private def rows (i : Fin 2) : Lanes :=
  Vector.ofFn fun j => BitVec.ofNat 16 (j.val+1+512*i.val)

def main : IO Unit := do
  let m := MlKem.Object.Encoder.image rows (Vector.replicate 32 77) (fun _ => 211)
  let p := expected 2 0
  let run := fun q => execute .first m (code .first q)
  let some good := run p | throw (IO.userError "missing vector baseline")
  check (good == PublicKey.encode (rows 0)) "vector loop matches the byte specification"
  let edited := (interval 2 0).modify 30 fun r => {r with code := r.code.set 2 0x77}
  check (decode .first edited).isNone "wrong near back edge"
  let short := (interval 3 0).modify 30 fun r => {r with code := r.code.set 1 0x81}
  check (decode .zero short).isNone "wrong short back edge"
  check (run {p with stride := 10} |>.isNone) "overlapping stores"
  check ((run {p with stop := 372}).map List.length == some 372) "one iteration short"
  check (run {p with stop := 396} |>.isNone) "no exit in 32 iterations"
  check (run {p with input := p.input+512} == some (PublicKey.encode (rows 1)))
    "pointer setup selects the next row"
  check (run {p with shuffle2 := 0xaa} == some good) "unused PSHUFD selectors do not affect MOVD"
  let some wrong := run {p with shuffle2 := 0xef} | throw (IO.userError "bad selector rejected")
  check (wrong != good) "low PSHUFD selector changes the extracted dword"
  let some masked := run {p with mask := p.mask.set 0 65534} | throw (IO.userError "mask rejected")
  let diff := (List.range 384).filter fun i => good[i]? != masked[i]?
  check (diff == (List.range 32).map (12 * ·)) "mask edit changes just byte 12j in each group"
  for k in [2,3,4] do
    let raw : Region := fun j => BitVec.ofNat 8 (255-j%17)
    let a := serialize k raw
    let b := MlKem.Object.Encoder.serialize k raw
    check (a.isSome && a == b) s!"arbitrary words above 4095, rank {k}"
