import CryptoAutomation.Symbolic
import MlKem.Machine.Lane

/-!
Decoder for the VEX.256 forms in the two pinned object sections. The file
uses slots 0 to 15 for YMM registers and one slot per aligned 32-byte region
of the frame after that. An unsupported operand or encoding returns none.
The three table base registers are fixed at loop entry.
-/
namespace MlKem.Object
open CryptoAutomation.Symbolic Machine

structure Raw where
  code : List Nat
  data : List Nat
  deriving Repr, DecidableEq

structure Image where
  init : List Raw
  setup : List Raw
  body : List Raw
  latch : List Raw
  exit : List Raw

inductive Op where
  | add | sub | low | high | shl | sar
  deriving Repr, DecidableEq

def words : Algebra Nat Op I16 where
  literal := BitVec.ofNat 16
  apply
    | .add => (· + ·)
    | .sub => (· - ·)
    | .low => (· * ·)
    | .high => mulHi
    | .shl => fun x y => x <<< y.toNat
    | .sar => fun x y => x.sshiftRight y.toNat

abbrev Instr := Write Nat Op
abbrev Lane := Arg Nat

structure Loop where
  rcx : List Nat
  rdx : List Nat
  rsi : List Nat
  rax : Nat

/-- Window in the aligned frame after the input copy, in 32-byte slots. -/
def base (inverse : Bool) : Nat := if inverse then 19 else 16
def frame (inverse : Bool) : Nat := if inverse then 0x520 else 0x4e0

namespace Decode

-- Prefix and ModR/M fields after inversion of R, B and vvvv. None of
-- these encodings extends the SIB index or selects VEX.W=1 or VEX.L=0.
structure Vex where
  map : Nat
  pp : Nat
  opcode : Nat
  reg : Nat
  v : Nat
  rm : Nat
  mode : Nat
  tail : List Nat

def vex (code : List Nat) : Option Vex := do
  guard (code.all (· < 256))
  let (p, q, op, m, tail) ← match code with
    | 0xc5 :: q :: op :: m :: tail => some (0x61 + q / 128 * 128, q % 128, op, m, tail)
    | 0xc4 :: p :: q :: op :: m :: tail => some (p, q, op, m, tail)
    | _ => none
  guard (q < 128 && q / 4 % 2 == 1 && p / 64 % 2 == 1)
  return ⟨p % 32, q % 4, op, m / 8 % 8 + 8 * (1 - p / 128),
    15 - q / 8, m % 8 + 8 * (1 - p / 32 % 2), m / 64, tail⟩

def stackSlot (inverse : Bool) (loop : Option Loop) (v : Vex) : Option Nat := do
  guard (v.rm == 4)
  let sib :: disp := v.tail | none
  let offset ← match v.mode, disp with
    | 0, [] => some 0
    | 1, [d] => if d < 128 then some d else none
    | 2, [a,b,0,0] => some (a + b*256)
    | _, _ => none
  let start ← match sib, loop with
    | 0x24, _ => some offset                   -- [rsp + disp]
    | 0x44, some l => some (offset + 2*l.rax)  -- [rsp + rax*2 + disp]
    | _, _ => none
  guard (start % 32 == 0 && start + 32 ≤ frame inverse)
  return 16 + start / 32

def rip (v : Vex) : Bool := v.mode == 0 && v.rm == 5 && v.tail == [0,0,0,0]

def operand (loop : Option Loop) (v : Vex) (data : List Nat) :
    Option (Nat → Lane) := do
  if v.mode == 3 then
    guard (v.tail.isEmpty && data.isEmpty)
    return fun j => .atLane v.rm j
  if rip v then
    guard (data.length == 16)
    return fun j => .imm (data[j]?.getD 0)
  let some l := loop | none
  guard (data.isEmpty && v.rm == 4 && l.rax % 32 == 0 && l.rax < 256)
  let sib :: disp := v.tail | none
  let t ← match sib with
    | 0x08 => some l.rcx
    | 0x10 => some l.rdx
    | 0x30 => some l.rsi
    | _ => none
  let off ← match v.mode, disp with
    | 0, [] => some 0
    | 2, [0,1,0,0] => some 128
    | _, _ => none
  guard (t.length == 256)
  return fun j => .imm (t[off + l.rax/2 + j]?.getD 0)

def arith (v : Vex) (o : Op) (rhs : Nat → Lane) : Instr :=
  ⟨v.reg, fun j => .binary o (.atLane v.v j) (rhs j)⟩

/-- VPERM2I128 and VPERM2F128 have the same bit selection here. -/
def perm (v : Vex) (imm j : Nat) : Lane :=
  let sel := imm / 16 ^ (j/8) % 16
  if sel ≥ 8 then .imm 0 else
    .atLane (if sel % 4 < 2 then v.v else v.rm) (8 * (sel % 2) + j%8)

def unpack (v : Vex) (width : Nat) (high : Bool) (j : Nat) : Lane :=
  let src := if j / width % 2 == 0 then v.v else v.rm
  let start := j/8 * 8 + (if high then 4 else 0) + j%8/(width*2)*width + j%width
  .atLane src start

def select (imm j : Nat) := j/8*8 + (imm / 4^(j/2%4) % 4)*2 + j%2

def shuffle (v : Vex) : Option (Nat → Lane) := do
  guard (v.mode == 3)
  match v.map, v.pp, v.opcode, v.tail with
  | 1, 1, 0x62, [] => return unpack v 2 false
  | 1, 1, 0x6a, [] => return unpack v 2 true
  | 1, 1, 0x6c, [] => return unpack v 4 false
  | 1, 1, 0x6d, [] => return unpack v 4 true
  | 1, 1, 0x70, [k] =>
    guard (v.v == 0)
    return fun j => .atLane v.rm (select k j)
  | 1, 0, 0xc6, [k] => return fun j => .atLane (if j%8 < 4 then v.v else v.rm) (select k j)
  | 3, 1, 0x02, [k] =>
    return fun j => .atLane (if k / 2^(j/2) % 2 == 1 then v.rm else v.v) j
  | 3, 1, 0x06, [k] | 3, 1, 0x46, [k] => return perm v k
  | 3, 1, 0x38, [k] =>
    return fun j => if j/8 == k%2 then .atLane v.rm (j%8) else .atLane v.v j
  | _, _, _, _ => none

def one (inverse : Bool) (loop : Option Loop) (r : Raw) : Option Instr := do
  let v ← vex r.code
  match v.map, v.pp, v.opcode with
  | 1, 1, 0x6f | 1, 0, 0x28 | 1, 1, 0x7f =>
    guard (r.data.isEmpty && v.v == 0)
    let s ← stackSlot inverse loop v
    let (dst, src) := if v.opcode == 0x7f then (s, v.reg) else (v.reg, s)
    return ⟨dst, fun j => .copy (.atLane src j)⟩
  | 2, 1, 0x79 =>
    guard (rip v && v.v == 0)
    let [x] := r.data | none
    return ⟨v.reg, fun _ => .copy (.imm x)⟩
  | 1, 1, 0xfd => return arith v .add (← operand loop v r.data)
  | 1, 1, 0xf9 => return arith v .sub (← operand loop v r.data)
  | 1, 1, 0xd5 => return arith v .low (← operand loop v r.data)
  | 1, 1, 0xe5 => return arith v .high (← operand loop v r.data)
  | 1, 1, 0x71 =>
    guard (v.mode == 3 && r.data.isEmpty)
    let [k] := v.tail | none
    let o ← match v.reg with
      | 4 => some Op.sar
      | 6 => some Op.shl
      | _ => none
    return ⟨v.v, fun j => .binary o (.atLane v.rm j) (.imm k)⟩
  | _, _, _ =>
    guard r.data.isEmpty
    let pick ← shuffle v
    return ⟨v.reg, fun j => .copy (pick j)⟩

end Decode

namespace Image

/-- Normalize only the observed XOR, LEA and padding forms. Keep the
inverse broadcast as a vector instruction at its original cut point. -/
def setupLoop (inverse : Bool) (rows : List Raw) : Option (Loop × List Raw) := do
  let (x, y, z, extra) ← match inverse, rows with
    | false, [⟨[0x31,0xc0],[]⟩, x, y, z, ⟨[0x0f,0x1f,0x40,0],[]⟩] =>
      some (x, y, z, [])
    | true, [⟨[0x31,0xc0],[]⟩, x, b, y, z,
        ⟨[0x66,0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0],[]⟩] => some (x, y, z, [b])
    | _, _ => none
  guard (x.code == [0x48,0x8d,0x0d,0,0,0,0] && y.code == [0x48,0x8d,0x15,0,0,0,0] &&
         z.code == [0x48,0x8d,0x35,0,0,0,0])
  return (⟨x.data, y.data, z.data, 0⟩, extra)

/-- ADD RAX,32 then CMP RAX,256 and JNE to the first byte of the body.
Each negative 32-bit displacement has three high bytes of 0xff.
Check the remaining byte against the combined body and latch lengths. -/
def closes (img : Image) : Bool :=
  match img.latch with
  | [⟨[0x48,0x83,0xc0,32],[]⟩, ⟨[0x48,0x3d,0,1,0,0],[]⟩,
     ⟨[0x0f,0x85,b,255,255,255],[]⟩] =>
    b < 256 && (img.body.map (·.code.length)).sum + 16 + b == 256
  | _ => false

/-- Follow the back edge until the comparison succeeds, failing on
exhausted fuel. The counter remains below 257 throughout both runs. -/
def repeatBody (inverse : Bool) (body : List Raw) : Nat → Loop → Option (List Instr)
  | 0, _ => none
  | fuel+1, l => do
    guard (l.rax < 256)
    let block ← body.mapM (Decode.one inverse (some l))
    let next := l.rax + 32
    if next == 256 then return block
    return block ++ (← repeatBody inverse body fuel {l with rax := next})

def decode (inverse : Bool) (img : Image) : Option (List Instr) := do
  guard img.closes
  let (l, extra) ← setupLoop inverse img.setup
  let before ← (img.init ++ extra).mapM (Decode.one inverse none)
  let loop ← repeatBody inverse img.body 8 l
  let after ← img.exit.mapM (Decode.one inverse none)
  return before ++ loop ++ after

end Image
end MlKem.Object
