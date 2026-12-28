import MlKem.Object.FrameLayout
import MlKem.Object.Refinement

/-!
Contract semantics of the two AVX2 transform wrappers. The arithmetic
body and the SSE2 callee use their existing register interpreters.
memcpy is an external contract. Model the released frame and the
callee's workspace as arbitrary bytes, preserving everything outside
the declared effects. The three pushed registers use actual byte slots.
-/
namespace MlKem.Object.Frame
open Machine CryptoAutomation.Symbolic

structure Saved where
  rbp : Slot
  r14 : Slot
  rbx : Slot

structure Caller where
  site : Site
  mem : Memory
  saved : Saved

structure Scratch where
  core : File I16
  sign : File I16
  released : Memory

structure Return where
  regs : Saved
  pc : Slot
  rsp : Nat
  rax : Nat
  mem : Memory

/-- PUSH RBP, MOV RBP,RSP, PUSH R14, PUSH RBX. -/
def save (c : Caller) : Memory :=
  let p := c.site.rsp
  let m := storeSlot c.mem (p-8) c.saved.rbp
  let m := storeSlot m (p-16) c.saved.r14
  storeSlot m (p-24) c.saved.rbx

/-- LEA RSP,[RBP−16] then three pops and RET. RAX was set to the
output pointer by the callee's MOV RAX,RDI. -/
def restore (m : Memory) (bp out : Nat) : Return :=
  let a := bp-16
  ⟨⟨readSlot m (a+16), readSlot m (a+8), readSlot m a⟩,
    readSlot m (a+24), a+32, out, m⟩

theorem save_slots (c : Caller) (h : 24 ≤ c.site.rsp) :
    readSlot (save c) (c.site.rsp-24) = c.saved.rbx ∧
    readSlot (save c) (c.site.rsp-16) = c.saved.r14 ∧
    readSlot (save c) (c.site.rsp-8) = c.saved.rbp ∧
    readSlot (save c) c.site.rsp = readSlot c.mem c.site.rsp := by
  unfold save
  refine ⟨slot_eq _ _ _, ?_, ?_, ?_⟩
  · rw [storeSlot, slot_keep _ _ _ _ _ (by omega), slot_eq]
  · rw [storeSlot, slot_keep _ _ _ _ _ (by omega), storeSlot,
      slot_keep _ _ _ _ _ (by omega), slot_eq]
  · simp only [storeSlot]
    rw [slot_keep _ _ _ _ _ (by omega), slot_keep _ _ _ _ _ (by omega),
      slot_keep _ _ _ _ _ (by omega)]

theorem save_input {inv : Bool} (c : Caller) (v : Valid inv c.site) :
    unpack (save c) c.site.src = unpack c.mem c.site.src := by
  have src := v.src
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := geometry v
  unfold Apart at src
  simp only [save, storeSlot]
  rw [unpack_keep _ _ _ _ _ (by omega), unpack_keep _ _ _ _ _ (by omega),
    unpack_keep _ _ _ _ _ (by omega)]

/-- First copy to the input window. Read the window used by the decoded
instructions, write the result there, then copy to the distinct argument
of canonicalize. The offsets at the two call sites are separate fields. -/
def compute (inv : Bool) (p : Plan) (c : Caller) (u : Scratch) : Lanes :=
  let b := aligned c.site - p.size
  let start := copy (save c) (b+p.into) c.site.src p.first
  let w := b + workOffset inv
  let result := Object.core inv (unpack start w) u.core
  let mid := write start w result
  let second := copy mid (b+p.temp) (b+p.fromCore) p.second
  Canonical.execute (unpack second (b+p.temp)) u.sign

theorem compute_eq {inv : Bool} (c : Caller) (u : Scratch) (v : Valid inv c.site) :
    compute inv (expected inv) c u =
      Object.transform inv (unpack c.mem c.site.src) u.core u.sign := by
  simp only [compute, fields, copy_eq, unpack_write, save_input c v, Object.transform]

/-- The copier's call frame is private. The sign callee may use its
return slot, a local frame and its red zone. On return the released
stack below the saved registers has unconstrained contents. -/
def effects (p : Plan) (callee : Nat) (c : Caller) (u : Scratch) (x : Lanes) :=
  let extra := 8+callee+128
  let b := aligned c.site - p.size
  let m := put (save c) (b-extra) (p.size+extra) u.released
  write m c.site.dst x

def execute (inv : Bool) (p : Plan) (callee : Nat) (c : Caller) (u : Scratch) :=
  restore (effects p callee c u (compute inv p c u)) (c.site.rsp-8) c.site.dst

def run (inv : Bool) (c : Caller) (u : Scratch) : Option Return := do
  let p ← decode (entry inv) (finish inv)
  let callee ← signSize signEntry signExit
  return execute inv p callee c u

theorem run_eq (inv : Bool) (c : Caller) (u : Scratch) :
    run inv c u = some (execute inv (expected inv) 680 c u) := by
  rw [run, decoded, size_eq]
  rfl

def returned (inv : Bool) (c : Caller) (u : Scratch) :=
  effects (expected inv) 680 c u (compute inv (expected inv) c u)

theorem returned_eq (inv : Bool) (c : Caller) (u : Scratch) :
    returned inv c u =
      write (put (save c) (lower inv c.site) (frame inv+816) u.released)
        c.site.dst (compute inv (expected inv) c u) := by
  rw [returned, effects, fields]
  rfl

theorem saved_slot {inv : Bool} (c : Caller) (u : Scratch) (v : Valid inv c.site)
    (a : Nat) (lo : c.site.rsp-24 ≤ a) (hi : a ≤ c.site.rsp) :
    readSlot (returned inv c u) a = readSlot (save c) a := by
  have dst := v.dst
  unfold Apart at dst
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := geometry v
  rw [returned_eq, write, slot_keep _ _ _ _ _ (by omega), slot_keep _ _ _ _ _ (by omega)]

/-- The caller can observe every byte outside the stack and destination.
This includes its input and the eight bytes of its own return address. -/
theorem unchanged {inv : Bool} (c : Caller) (u : Scratch) (v : Valid inv c.site)
    {j : Nat} (hs : j < lower inv c.site ∨ c.site.rsp ≤ j)
    (hd : j < c.site.dst ∨ c.site.dst+512 ≤ j) :
    returned inv c u j = c.mem j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := geometry v
  rw [returned_eq, write, outside _ _ _ _ hd, outside _ _ _ _ (by omega)]
  simp only [save, storeSlot]
  rw [outside _ _ _ _ (by omega), outside _ _ _ _ (by omega),
    outside _ _ _ _ (by omega)]

/-- An exact postcondition for the visible result, three saved registers,
return address, stack pointer, returned pointer and the frame condition. -/
structure Post (inv : Bool) (c : Caller) (r : Return) : Prop where
  output : unpack r.mem c.site.dst =
    (if inv then Object.inverse else Object.forward) (unpack c.mem c.site.src)
  preserved : r.regs = c.saved
  returnPC : r.pc = readSlot c.mem c.site.rsp
  returnSP : r.rsp = c.site.rsp + 8
  result : r.rax = c.site.dst
  stable : ∀ j, (j < lower inv c.site ∨ c.site.rsp ≤ j) →
    (j < c.site.dst ∨ c.site.dst+512 ≤ j) → r.mem j = c.mem j

theorem post {inv : Bool} (c : Caller) (u : Scratch) (v : Valid inv c.site) :
    Post inv c (execute inv (expected inv) 680 c u) := by
  have enough := (geometry v).pushes
  have slots := save_slots c enough
  change Post inv c (restore (returned inv c u) (c.site.rsp-8) c.site.dst)
  constructor
  · change unpack (returned inv c u) c.site.dst = _
    rw [returned_eq, unpack_write, compute_eq c u v, transform_eq]
    cases inv <;> simp only [↓reduceIte, Bool.false_eq_true, Object.inverse,
      Object.forward, transform_eq]
  · simp only [restore]
    rw [show c.site.rsp-8-16+16 = c.site.rsp-8 by omega,
      show c.site.rsp-8-16+8 = c.site.rsp-16 by omega,
      show c.site.rsp-8-16 = c.site.rsp-24 by omega,
      saved_slot c u v _ (by omega) (by omega), saved_slot c u v _ (by omega) (by omega),
      saved_slot c u v _ (by omega) (by omega), slots.1, slots.2.1, slots.2.2.1]
  · simp only [restore]
    rw [show c.site.rsp-8-16+24 = c.site.rsp by omega, saved_slot c u v _ (by omega) (by omega),
      slots.2.2.2]
  · change c.site.rsp-8-16+32 = c.site.rsp+8
    omega
  · rfl
  · exact fun _ hs hd => unchanged c u v hs hd

theorem correct {inv : Bool} (c : Caller) (u : Scratch) (v : Valid inv c.site) :
    ∃ r, run inv c u = some r ∧ Post inv c r :=
  ⟨_, run_eq inv c u, post c u v⟩

/-- Each invocation starts with a fresh copy of the supplied caller
and marshals its input into the source region. -/
def invoke (inv : Bool) (c : Caller) (u : Scratch) (x : Lanes) : Option Lanes :=
  let init := { c with mem := write c.mem c.site.src x }
  (run inv init u).map fun r => unpack r.mem c.site.dst

theorem invoke_eq {inv : Bool} (c : Caller) (u : Scratch) (x : Lanes) (v : Valid inv c.site) :
    invoke inv c u x = some ((if inv then Object.inverse else Object.forward) x) := by
  let init := { c with mem := write c.mem c.site.src x }
  obtain ⟨r, hr, ok⟩ := correct (inv := inv) init u v
  have out := ok.output
  change unpack r.mem c.site.dst =
    (if inv then Object.inverse else Object.forward) (unpack (write c.mem c.site.src x) c.site.src) at out
  rw [unpack_write] at out
  rw [invoke, hr, Option.map_some, out]

def product (f g : Caller) (u w : Scratch) (a b : Lanes) : Option Lanes := do
  let x ← invoke false f u a
  let y ← invoke false f u b
  invoke true g w (Object.multiply x y)

/-- Reuse the existing product proof under the two call contracts.
The prepared multiply-accumulate still uses its arithmetic interface. -/
theorem product_correct (f g : Caller) (u w : Scratch)
    (vf : Valid false f.site) (vg : Valid true g.site) (a b : Poly) :
    product f g u w (load a) (load b) = some (load (schoolbook a b)) := by
  simp only [product, invoke_eq f u _ vf, invoke_eq g w _ vg, Bool.false_eq_true,
    ↓reduceIte, Bind.bind, Option.bind_some, Object.product_correct]

end MlKem.Object.Frame
