import MlKem.Object.Frame

/-! Return values, outgoing memory and local changes to call instructions. -/
open MlKem MlKem.Machine MlKem.Object.Frame

private def check (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError s!"failed call control {label}")
  IO.println s!"call · {label}"

private def same (a b : Slot) : Bool := (List.finRange 8).all fun i => a i == b i

private def caller (s : Site) : Caller :=
  ⟨s, fun j => BitVec.ofNat 8 (191 + j/3), ⟨fun i => BitVec.ofNat 8 i.val,
    fun i => BitVec.ofNat 8 (i.val+32), fun i => BitVec.ofNat 8 (i.val+64)⟩⟩

private def scratch : Scratch := ⟨fun _ _ => 321, fun _ _ => 456, fun _ => 173⟩

private def ramp : Lanes := Vector.ofFn fun i => BitVec.ofNat 16 ((17*i.val+3)%3329)

private def scenario (inv : Bool) (s : Site) (_ : Valid inv s) : IO Unit := do
  let c := caller s
  let start := {c with mem := write c.mem s.src ramp}
  let some r := run inv start scratch | throw (IO.userError "wrapper did not return")
  let model := if inv then MlKem.Object.inverse ramp else MlKem.Object.forward ramp
  check (unpack r.mem s.dst == model && unpack r.mem s.src == ramp &&
    same r.regs.rbp c.saved.rbp && same r.regs.r14 c.saved.r14 && same r.regs.rbx c.saved.rbx &&
    same r.pc (readSlot c.mem s.rsp) && r.rax == s.dst && r.rsp == s.rsp+8 &&
    [s.dst-1, s.dst+512, lower inv s-1, s.rsp+8].all (fun j => r.mem j == c.mem j))
    s!"inverse={inv}, entry RSP={s.rsp}, unaligned input and output"

def main : IO Unit := do
  for inv in [false,true] do
    scenario inv ⟨32760,1025,2049⟩ (fixture inv)
    scenario inv ⟨16392,23553,20501⟩ (by cases inv <;> constructor <;> decide)
  let badCall := (entry false).modify 9 fun r => {r with target := .sign}
  check (decode badCall (finish false)).isNone "unchanged call bytes with a different target"
  let badPop := (finish true).modify 10 fun r => {r with code := [0x5d]}
  check (decode (entry true) badPop).isNone "pop into the wrong saved register"
  check (signSize signEntry (signEnd 672)).isNone "callee releases an unequal stack size"
  let c := caller ⟨32760,1025,2049⟩
  let start := {c with mem := write c.mem c.site.src ramp}
  let p := expected true
  let good := compute true p start scratch
  for (name,q) in [("short input", {p with first := 511}),
      ("zero input bias", {p with into := 0}),
      ("wrong copy source", {p with fromCore := 64}), ("short output", {p with second := 511})] do
    let some edit := decode (prelude q) (epilogue q) | throw (IO.userError s!"{name} must decode")
    check (compute true edit start scratch != good) s!"{name} changed the result"
