import MlKem.Object.Window

/-!
Exercise nonzero, reversed, unaligned and near-limit slices. A bad stride
must affect a later term, while the first term remains unchanged.
-/
open MlKem.Machine MlKem.Object MlKem.Object.Window

private def ramp (seed : Nat) : Lanes :=
  Vector.ofFn fun j => BitVec.ofNat 16 ((seed*1871+53*j.val)%3329)

private def surrounding : Surroundings :=
  ⟨fun a => a.setWidth 8, fun i => addr (i+2), fun i j => BitVec.ofNat 32 (i+3*j+1)⟩

private def expect (good : Bool) (label : String) : IO Unit := do
  unless good do throw (IO.userError s!"failed cursor control {label}")
  IO.println label

private def edited (q : Params) (b : Bases) (first : Nat) (ps : List Pair) :
    Option Lanes := do
  let m := image b first (ps.map block) surrounding.rest
  let h := header b first ps.length surrounding.extra
  let s ← outer q h m (Mac.start surrounding.scratch)
  return Canonical.execute (Mac.finish s) (fun _ _ => 0)

private def different (x y : Option Lanes) : Bool :=
  match x, y with
  | some a, some b => a != b
  | _, _ => false

def main : IO Unit := do
  let b : Bases := ⟨16387, 4097⟩
  let xs := [(ramp 3, ramp 5), (ramp 7, ramp 11)]
  let first := 3
  let ref := some (MlKem.Object.accumulate xs)
  expect (Window.accumulate b first [] surrounding == some (MlKem.Object.accumulate []))
    "empty slice skips update"
  expect (Window.accumulate b first xs surrounding == ref)
    "unaligned inputs, right array below left"
  let highBase : Bases := ⟨2^64 - 512*5 - 1, 0⟩
  expect (Window.accumulate highBase first xs surrounding == ref)
    "last left byte at 2^64 - 2"
  let m := image b first (xs.map block) surrounding.rest
  let h := header b first xs.length surrounding.extra
  let start := Mac.start surrounding.scratch
  expect (loop pinned m (addr 5) 1 (enter pinned h) start).isNone
    "one unit of fuel cannot finish two terms"
  for (q,label) in [({pinned with leftStep := 514}, "left"),
      ({pinned with rightStep := 770}, "right")] do
    let one := xs.take 1
    expect (edited q b first one == some (MlKem.Object.accumulate one) &&
        different (edited q b first xs) ref)
      (label ++ " stride edit diverges on term two")
  let one := xs.take 1
  expect (different (edited {pinned with bias := 510} b first one)
    (some (MlKem.Object.accumulate one)))
    "incorrect RSI bias changes the first group of loads"
  expect (edited {pinned with beginAt := 40} b first xs ==
      some (MlKem.Object.accumulate []))
    "reading the limit as the starting index skips both terms"
