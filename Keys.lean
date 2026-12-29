import MlKem.Object.Migration

/-!
Read sampled public test cases, with no expected answers in the input.
Cross-check the arithmetic, memory and coefficient models before emitting bytes.
-/
open MlKem MlKem.PublicKey

private def fixed {α : Type} (n : Nat) (xs : List α) : IO (Vector α n) := do
  let a := xs.toArray
  if h : a.size = n then return ⟨a,h⟩
  else throw (IO.userError s!"expected {n} entries, got {a.size}")

private def values (bound : Nat) (s : String) : IO (List (Fin bound)) :=
  (s.splitOn ",").mapM fun t => do
    let some n := t.toNat? | throw (IO.userError "bad number")
    if h : n < bound then return ⟨n,h⟩
    else throw (IO.userError s!"word outside [0,{bound})")

private def parse (k : Nat) (seed : String) (fields : List String) : IO (Inputs k) := do
  unless 2 ≤ k && k ≤ 4 do throw (IO.userError "bad rank")
  unless fields.length == k*k + 2*k do throw (IO.userError "bad polynomial count")
  let rho ← fixed 32 ((← values 256 seed).map fun b => BitVec.ofNat 8 b.val)
  let polys ← fields.mapM fun p => do fixed 256 (← values 3329 p)
  let rows ← (List.range k).mapM fun i => fixed k ((polys.drop (i*k)).take k)
  let matrix ← fixed k rows
  let s ← fixed k ((polys.drop (k*k)).take k)
  let e ← fixed k (polys.drop (k*k + k))
  return ⟨matrix, s, e, rho⟩

private def check {k : Nat} (x : Inputs k) : IO (List Nat) := do
  let sh := transform x.s
  let eh := transform x.e
  let c := Object.Client.fixture
  for i in List.finRange k do
    let actual := rowAt c.bases c.first c.surroundings x.matrix[i.val] sh eh[i.val]
    unless actual == some (row x.matrix[i.val] sh eh[i.val]) do
      throw (IO.userError s!"byte-addressed iteration differs at row {i.val}")
  let result := (key x).map BitVec.toNat
  unless result == spec x do throw (IO.userError "coefficient specification differs")
  let linked := Object.Encoder.publicBytes x c.padding
  unless linked.map (List.map BitVec.toNat) == some result do
    throw (IO.userError "linked encoder differs")
  let some output := Object.Client.publicBytes c x
    | throw (IO.userError "composed client did not return")
  let bytes := output.map BitVec.toNat
  unless bytes == result do throw (IO.userError "composed client differs")
  unless Object.SsePack.publicBytes c x == some output do
    throw (IO.userError "vectorized and scalar public key models differ")
  return bytes

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--public-rows"] do
    throw (IO.userError "usage: keys [--public-rows]")
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let id :: rank :: seed :: fields := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "bad input")
    let some tc := id.toNat? | throw (IO.userError "bad case")
    let some k := rank.toNat? | throw (IO.userError "bad rank")
    let x ← parse k seed fields
    if args.isEmpty then
      let bytes ← check x
      IO.println s!"{tc} {String.intercalate "," (bytes.map toString)}"
    else
      -- Record public rows before either serializer runs. No expected bytes are read.
      let rows := Object.Encoder.outputRows x
      let words := rows.toList.flatMap fun row => row.toList.map BitVec.toNat
      IO.println s!"{tc} {String.intercalate "," (words.map toString)}"
