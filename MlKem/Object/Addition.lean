import MlKem.Object.Canonical
import MlKem.Object.AdditionData
import MlKem.Dot

/-!
module-lattice's add forms a+b−q in a 512-byte temporary and calls the
sign-correction routine. XMM registers use slots 0..15. RSI, RDX and RSP
are modeled as three disjoint 32-slot regions starting at 16, 48 and 80.
-/
namespace MlKem.Object.Addition
open Machine CryptoAutomation.Symbolic
open Canonical (Command Kind algebra)
open Lean.Grind
open scoped Fin.NatCast Fin.IntCast

def slot (v : Canonical.SSE) (stack : Bool) : Option Nat := do
  let (base, disp) ← match stack, v.rm, v.tail with
    | true, 4, 0x24 :: tail => some (80, tail)
    | false, 6, tail => some (16, tail)
    | false, 2, tail => some (48, tail)
    | _, _, _ => none
  let n ← match v.mode, disp with
    | 0, [] => some 0
    | 1, [d] => if d < 128 then some d else none
    | 2, [lo,hi,0,0] => some (lo+256*hi)
    | _, _ => none
  guard (n % 16 == 0 && n < 512)
  return base + n/16

def one (r : Raw) : Option Command := do
  let v ← Canonical.parse r.code
  match v.pp, v.op with
  | 0xf3, 0x6f =>
    guard r.data.isEmpty
    let src ← slot v false
    return ⟨v.reg, fun j => .copy (.atLane src j)⟩
  | 0x66, 0x7f =>
    guard r.data.isEmpty
    let dst ← slot v true
    return ⟨dst, fun j => .copy (.atLane v.reg j)⟩
  | 0x66, 0x6f =>
    guard (v.mode == 0 && v.rm == 5)
    Canonical.one r
  | 0x66, 0xfd =>
    guard (v.mode == 3)
    Canonical.one r
  | _, _ => none

def layout : Layout Nat := ⟨112, 8, fun i => 16 ≤ i && i < 80, (· < 65536)⟩

def expression (i : Nat) : Formula.Tree Nat Kind :=
  let x := Term.ref (16+i/8, i%8)
  let y := Term.ref (48+i/8, i%8)
  .bin .add (.bin .add x y) (.lit 62207)

def check (p : List Command) : Bool :=
  let state := Formula.simulate 8 p
  (List.range 256).all fun i =>
    (state.read (80+i/8) (i%8)).matchesWith Canonical.swap (expression i)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option Elab.async false

theorem decoded : (Image.addition.mapM one).isSome := by decide +kernel

def program := (Image.addition.mapM one).get decoded

theorem scanned : layout.scan [] program = true := by decide +kernel
theorem checked : check program = true := by decide +kernel

theorem output (s : File I16) (i : Nat) (hi : i < 256) :
    run algebra s program (80+i/8) (i%8) =
      s (16+i/8) (i%8) + s (48+i/8) (i%8) - 3329 := by
  have h := checked
  unfold check at h
  calc
    _ = Formula.value algebra s (expression i) :=
      Formula.output Canonical.comm s (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    _ = _ := by
      rw [BitVec.sub_eq_add_neg, show -(3329 : I16) = BitVec.ofNat 16 62207 by decide]
      rfl

def input (x y : Lanes) (scratch : File I16) : File I16 := fun r j =>
  if 16 ≤ r ∧ r < 48 ∧ j < 8 then read x ((r-16)*8+j)
  else if 48 ≤ r ∧ r < 80 ∧ j < 8 then read y ((r-48)*8+j)
  else scratch r j

def core (x y : Lanes) (scratch : File I16) : Lanes :=
  let s := Replay.execute 8 algebra (input x y scratch) program
  Vector.ofFn fun i => s.read (80+i.val/8) (i.val%8)

def execute (x y : Lanes) (a b : File I16) := Canonical.execute (core x y a) b

theorem core_word (x y : Lanes) (s : File I16) {i : Nat} (hi : i < 256) :
    read (core x y s) i = read x i + read y i - 3329 := by
  rw [core, read_get _ hi, Vector.getElem_ofFn, Replay.read_execute, output _ _ hi]
  simp only [input]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show (16+i/8-16)*8+i%8 = i by omega, show (48+i/8-48)*8+i%8 = i by omega]

/-- For canonical inputs the temporary is in [−3329,3327]. -/
theorem field (a b : F) :
    canonicalize (liftF a + liftF b - 3329) = liftF (a+b) := by
  have h : (liftF a + liftF b - 3329).toInt = (a.val : Int) + b.val - 3329 := by
    rw [BitVec.toInt_sub, BitVec.toInt_add, toInt_lift, toInt_lift,
      show (3329 : I16).toInt = 3329 by decide,
      bmod16 (x := (a.val : Int)+b.val) (by omega), bmod16 (by omega)]
  rw [canonicalize_exact _ (by omega), residue, h]
  apply congrArg liftF
  have z : ((a.val + (b.val : Int) - 3329 : Int) : F) = ((a.val + b.val : Int) : F) := by
    rw [IsCharP.intCast_ext_iff 3329]
    omega
  rw [z, Ring.intCast_add, Ring.intCast_natCast, Ring.intCast_natCast]
  apply Fin.ext
  change (a.val % 3329 + b.val % 3329) % 3329 = (a.val + b.val) % 3329
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem correct (a b : Poly) (x y : File I16) :
    execute (load a) (load b) x y = load (addPoly a b) := by
  rw [execute, Canonical.correct]
  apply buffer_ext
  intro i hi
  rw [read_map _ _ hi, core_word _ _ _ hi, load, load, load,
    read_map _ _ hi, read_map _ _ hi, read_map _ _ hi, read_add _ _ hi, field]

end MlKem.Object.Addition
