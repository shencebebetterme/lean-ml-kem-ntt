import MlKem.Object.Access
import MlKem.Object.Refinement
import MlKem.Object.Witness

/-!
Regression tests for the translator and symbolic checker.
All edits are made to immutable copies in Lean. The table edit
has one deliberately insensitive sample and a separate witness.
-/
open MlKem MlKem.Object MlKem.Machine CryptoAutomation.Symbolic

private def changeByte (rows : List Raw) (pc pos v : Nat) : List Raw :=
  rows.modify pc fun r => {r with code := r.code.set pos v}

private def changeData (rows : List Raw) (pc pos : Nat) : List Raw :=
  rows.modify pc fun r => {r with data := r.data.modify pos (· + 1)}

private def reject (label : String) (inv : Bool) (img : Image) : IO Unit := do
  if (img.decode inv).isSome then throw (IO.userError s!"unexpected decode of {label}")
  IO.println s!"{label} · rejected at decode"

private def probe : Lanes :=
  Vector.ofFn fun i => BitVec.ofNat 16 ((i.val*i.val + 7*i.val + 3) % 3329)

private def compare (label : String) (inv : Bool) (img : Image)
    (symbolCount changeCount first : Nat) (input := probe) : IO Unit := do
  let some p := img.decode inv | throw (IO.userError s!"failed decode of {label}")
  let symbols := Witness.mismatches p inv
  let result := runWords inv p input (fun _ _ => 0)
  let changed := Witness.differences (target inv input (finish inv)) result
  let head := fun n => if n == 0 then none else some first
  unless symbols.length == symbolCount && symbols.head? == head symbolCount &&
      changed.length == changeCount && changed.head? == head changeCount do
    throw (IO.userError s!"{label} · unexpected mismatches {symbols.length} / {changed.length}")
  IO.println s!"{label} · symbolic {symbols.length}, concrete {changed.length}"

def main : IO Unit := do
  let f := Image.forward
  let g := Image.inverse
  compare "forward" false f 0 0 0
  compare "inverse" true g 0 0 0
  reject "short jump" false {f with latch := changeByte f.latch 2 2 0x43}
  reject "wrong stride" true {g with latch := changeByte g.latch 0 3 0x10}
  reject "unaligned frame" false {f with init := changeByte f.init 0 5 1}
  reject "past frame" false {f with init := changeByte f.init 0 6 5}
  reject "truncated table" true {g with setup := g.setup.modify 1 fun r => {r with data := r.data.tail}}
  reject "128-bit width" true {g with body := changeByte g.body 0 1 0xf8}
  compare "blend mask" false {f with body := changeByte f.body 19 5 0xab} 32 32 0
  compare "first multiplier" false {f with init := changeData f.init 1 0} 256 256 0
  compare "inverse table" true Witness.edited 64 0 2
  compare "inverse table witness" true Witness.edited 64 64 2 (Witness.spike 2 161)
  compare "Barrett shift" false {f with exit := changeByte f.exit 8 4 9} 16 8 0
  compare "inverse shuffle" true {g with body := changeByte g.body 4 4 0xdc} 256 256 0
  compare "scale shift" true {g with exit := changeByte g.exit 386 5 6} 16 16 32

-- A dead read must be checked even when the bad value is overwritten.
private def readScratch : Instr := ⟨7, fun j => .copy (.atLane 0 j)⟩
private def setZero (i : Nat) : Instr := ⟨i, fun _ => .copy (.imm 0)⟩

example : Access.scan false [] [readScratch, setZero 7] = false := by decide +kernel
example : Access.scan false [] [setZero 0, readScratch] = true := by decide +kernel
example : Access.scan false [] [⟨0, fun _ => .copy (.atLane 16 16)⟩] = false := by decide +kernel
