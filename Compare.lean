import Lean.Data.Json
import MlKem

/-! Streaming comparison of signed portable and packed AVX2 stages, dispatch outputs and Lean.
The coverage manifest is independent of the Rust emitter. -/

open MlKem MlKem.Machine
open Lean (Json toJson)

private def csv (s : String) : IO (List Int) := do
  (s.splitOn ",").mapM fun field => do
    let some x := field.toInt? | throw (IO.userError "invalid integer")
    return x

private def input (s : String) : IO Poly := do
  let values ← (← csv s).mapM fun x => do
    unless 0 ≤ x && x < 3329 do throw (IO.userError "input is outside [0,3329)")
    return Fin.ofNat 3329 x.toNat
  let a := values.toArray
  if h : a.size = 256 then return ⟨a,h⟩
  else throw (IO.userError s!"expected 256 lanes, got {a.size}")

private def expect (label : String) (got : List Int) (encoded : String) : IO Unit := do
  let want ← csv encoded
  unless got.length == want.length do throw (IO.userError s!"{label} size mismatch")
  for x in got, y in want, i in [0:got.length] do
    if x != y then throw (IO.userError s!"{label} lane {i} Lean {x}, Rust {y}")

private def unsigned (v : Lanes) : List Int := v.toList.map (Int.ofNat ·.toNat)
private def signed (v : Lanes) : List Int := v.toList.map (·.toInt)

private def tables (avx2 : Bool) (args : List String) : IO Unit := do
  let zs :: qis :: gs :: scales :: routes := args | throw (IO.userError "bad constant record")
  let ws := (List.range 128).map (fun i => mont (factor i))
  expect "zetas" (ws.map (·.toInt)) zs
  expect "zetas_qinv" (ws.map (fun w => (w * qinv).toInt)) qis
  expect "gamma" ((List.range 128).map (fun i => Int.ofNat (baseFactor i).val)) gs
  expect "scales" ([mont invScale, mont invScale * qinv, qinv, mont 65536].map (·.toInt)) scales

  unless routes.length == (if avx2 then 4 else 0) do
    throw (IO.userError "shuffle capture count")
  if avx2 then
    let ids : Lanes := Vector.ofFn fun i => BitVec.ofNat 16 (i.val + 1)
    let ops := [Source.Simd.swap_halves, Source.Simd.swap_quarters,
      Source.Simd.split_eighths, Source.Simd.join_eighths]
    for op in ops, name in ["halves","quarters","split","join"], row in routes do
      expect ("shuffle " ++ name) (signed (Source.Simd.rearrange op ids)) row

/-- The optional viewer export records both sets of values while validating
the stream. Output is emitted only once the complete manifest has passed. -/
private def transform (label : String) (inv avx2 capture : Bool) (args : List String) :
    IO (Option Json) := do
  let x :: tail := args | throw (IO.userError "missing polynomial")
  let some answer := tail.getLast? | throw (IO.userError "missing result")
  let n := if avx2 then 15 else 8
  unless tail.length == n do throw (IO.userError s!"{label} expected {n} output fields")
  let p ← input x
  let order := if inv then schedule.reverse else schedule
  let slot := if inv then AVX2.reverseSlot else AVX2.slot
  let portable := if inv then Source.inverseTrace (load p) else Source.forwardTrace (load p)
  for s in order, row in tail.take 7 do
    expect s!"{label} len={s.len}" (signed portable[(slot s).val]) row
  let packed := if inv then Source.Simd.inverseTrace (load p) else Source.Simd.forwardTrace (load p)
  if avx2 then
    for s in order, row in (tail.drop 7).dropLast do
      expect s!"{label} AVX2 len={s.len}" (signed packed[(slot s).val]) row
  let simd := if inv then AVX2.finishInverse packed[6] else AVX2.finishForward packed[6]
  expect (label ++ " AVX2 model") (unsigned simd) answer
  let word := if inv then inverse (load p) else forward (load p)
  let source := if inv then MlKem.Source.inverse (load p) else MlKem.Source.forward (load p)
  let intrinsic := if inv then MlKem.Source.Simd.inverse (load p) else MlKem.Source.Simd.forward (load p)
  expect (label ++ " Rust quotations") (unsigned source) answer
  expect (label ++ " AVX2 quotations") (unsigned intrinsic) answer
  let caller : MlKem.Object.Frame.Caller :=
    ⟨⟨32760,1025,2049⟩, fun _ => 19, ⟨fun _ => 1, fun _ => 2, fun _ => 3⟩⟩
  let scratch : MlKem.Object.Frame.Scratch := ⟨fun _ _ => 33, fun _ _ => 52, fun _ => 89⟩
  let some decoded := MlKem.Object.Frame.invoke inv caller scratch (load p)
    | throw (IO.userError s!"{label} decoded wrapper failed")
  expect (label ++ " decoded wrapper") (unsigned decoded) answer
  let spec := if inv then intt p else direct p
  expect (label ++ " machine") (unsigned word) answer
  expect (label ++ " spec") (unsigned (load spec)) answer
  unless capture do return none
  let observed ← (tail.take 7).mapM csv
  let registers ← ((tail.drop 7).dropLast).mapM csv
  let midpoint := if inv then
      toJson (signed (Source.Simd.inverseMidpoint (load p)))
    else Json.null
  return some <| Json.mkObj [
    ("label", toJson label), ("input", toJson (← csv x)),
    ("portableRust", toJson observed), ("portableLean", toJson (portable.toList.map signed)),
    ("avx2Rust", if avx2 then toJson registers else .null),
    ("avx2Lean", toJson (packed.toList.map signed)), ("midpointLean", midpoint),
    ("canonicalRust", toJson (← csv answer)), ("canonicalLean", toJson (unsigned (load spec)))]

private def viewerData (records : Array Json) : Json :=
  let lanes := List.range 256
  let route (s : Stage) := toJson (lanes.map (AVX2.layout s))
  Json.mkObj [
    ("version", toJson 1), ("records", .arr records),
    ("packed2", route .l2), ("packed4", route .l4),
    ("packed8", route .l8),
    ("twiddles", toJson ((List.range 128).map fun i => (factor i).val)),
    ("montgomery", toJson ((List.range 128).map fun i => (mont (factor i)).toInt))]

private def mac (label : String) (k : Nat) (args : List String) : IO Unit := do
  let [answer,dot] := args.drop (2*k) | throw (IO.userError s!"{label} expected MAC and dot")
  let inputs ← (args.take (2*k)).mapM input
  let pairs := (List.range k).map fun j => (inputs[2*j]!, inputs[2*j+1]!)
  expect (label ++ " machine") (unsigned (accumulate (pairs.map loadPair))) answer
  expect (label ++ " Rust quotations") (unsigned (MlKem.Source.accumulate (pairs.map loadPair))) answer
  expect (label ++ " spec") (unsigned (load (sumNTT pairs))) answer
  let operands := pairs.map loadPair
  expect (label ++ " schoolbook dot") (unsigned (load (dotSpec pairs))) dot
  expect (label ++ " portable dot") (unsigned (Source.dot operands)) dot
  expect (label ++ " AVX2 dot") (unsigned (Source.Simd.dot operands)) dot
  expect (label ++ " decoded MAC") (unsigned (MlKem.Object.accumulate operands)) answer
  let decoded := MlKem.Object.dot operands
  expect (label ++ " decoded dot") (unsigned decoded) dot
  -- Re-run against byte arrays from a nonzero iterator index. Supply
  -- nonzero values for unused fields, scratch and out-of-slice bytes.
  let base : MlKem.Object.Window.Bases := ⟨4096,16384⟩
  let env : MlKem.Object.Window.Surroundings :=
    ⟨fun _ => 0xa5, fun _ => 0x2f, fun _ _ => 0xbad⟩
  let some byAddress := MlKem.Object.Window.accumulate base 3 operands env
    | throw (IO.userError s!"{label} byte MAC failed to exit")
  let some byDot := MlKem.Object.Window.dot base 3 operands env
    | throw (IO.userError s!"{label} byte dot failed to exit")
  expect (label ++ " byte MAC") (unsigned byAddress) answer
  expect (label ++ " byte dot") (unsigned byDot) dot

private def convolution (label : String) (args : List String) : IO Unit := do
  let [x,y,answer] := args | throw (IO.userError "bad product record")
  let a ← input x
  let b ← input y
  let word := inverse (multiply (forward (load a)) (forward (load b)))
  expect (label ++ " machine") (unsigned word) answer
  let source := MlKem.Source.inverse (MlKem.Source.multiply
    (MlKem.Source.forward (load a)) (MlKem.Source.forward (load b)))
  expect (label ++ " Rust quotations") (unsigned source) answer
  let decoded := MlKem.Object.inverse (MlKem.Object.multiply
    (MlKem.Object.forward (load a)) (MlKem.Object.forward (load b)))
  expect (label ++ " decoded product") (unsigned decoded) answer
  expect (label ++ " schoolbook") (unsigned (load (schoolbook a b))) answer

private def expected (all : Bool) : List String :=
  let basis := if all then List.range 256 else [0,1,2,31,32,127,128,255]
  let samples := (List.range (if all then 32 else 4)).map (fun i => s!"sample-{i}")
  let inputs := ["zero","ones","max","alternating","ramp","middle"] ++
    basis.map (fun i => s!"basis-{i}") ++ samples
  ["tables/constants"] ++
    inputs.flatMap (fun s => ["fwd/" ++ s, "inv/" ++ s]) ++
    (["wrap","max"] ++ samples).flatMap (fun s =>
      ["mac1","mac2","mac3","mac4","conv"].map (fun op => op ++ "/" ++ s))

def main (args : List String) : IO Unit := do
  let all := args == ["--all"]
  let viewer := args == ["--viewer"]
  unless args.isEmpty || all || viewer do throw (IO.userError "usage: compare [--all|--viewer]")
  let mut records := #[]
  let stdin ← IO.getStdin
  let avx2 ← match (← stdin.getLine).trimAscii.toString with
    | "ntt-v3 avx2=true" => pure true
    | "ntt-v3 avx2=false" => pure false
    | _ => throw (IO.userError "expected ntt-v3 feature header")
  let mut missing := expected all
  let mut stages := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let kind :: name :: fields := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "bad record")
    let label := kind ++ "/" ++ name
    unless missing.contains label do throw (IO.userError s!"unexpected or repeated {label}")
    missing := missing.erase label
    match kind with
    | "tables" => tables avx2 fields
    | "fwd" | "inv" =>
      let capture := viewer && ["sample-0", "basis-255", "ramp", "max"].contains name
      if let some row ← transform label (kind == "inv") avx2 capture fields then
        records := records.push row
      stages := stages + 7
    | "conv" => convolution label fields
    | _ =>
      let some k := (kind.drop 3).toString.toNat? | throw (IO.userError s!"bad kind {kind}")
      mac label k fields
  if let label :: _ := missing then throw (IO.userError s!"missing {label}")
  if viewer then
    IO.println (viewerData records).compress
    return
  let packed := if avx2 then stages * 256 else 0
  IO.println s!"Matched {(expected all).length} records, {stages * 256} portable and {packed} AVX2 signed stage lanes."
