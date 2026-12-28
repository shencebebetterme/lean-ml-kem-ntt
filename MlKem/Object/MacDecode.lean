import MlKem.Object.Prepare
import MlKem.Object.MacWords

/-!
One 32-byte slot contains eight dword lanes. Slots 16..63 are the three
512-byte stack regions for c0, c1 and output. Slots 64..79 are adjacent
pairs of the current left operand. Slots 80..127 each expose eight words
from one prepared stream, for VPMOVSXWD. The iterator supplies the next
pair of disjoint read-only regions at each outer iteration.
-/
namespace MlKem.Object.Mac
open CryptoAutomation.Symbolic Decode

structure Program where
  init : List Command
  step : List Command
  finish : List Command

def copy (dst src : Nat) : Command :=
  ⟨dst, fun j => .copy (.atLane src j)⟩

def binary (dst : Nat) (kind : Kind) (a b : Nat) : Command :=
  ⟨dst, fun j => .binary kind (.atLane a j) (.atLane b j)⟩

def broadcast (dst n : Nat) : Command := ⟨dst, fun _ => .copy (.imm n)⟩

def clearSlot (r : Raw) : Option Command := do
  let v ← vex r.code
  guard (r.data.isEmpty && v.map == 1 && v.pp == 2 && v.opcode == 0x7f &&
    v.reg == 0 && v.v == 0 && v.rm == 4)
  let off ← match v.mode, v.tail with
    | 0, [0x24] => some 0
    | 1, [0x24,n] => if n < 128 then some n else none
    | 2, [0x24,a,b,0,0] => some (a + 256*b)
    | _, _ => none
  guard (off % 32 == 0 && off < 1536)
  return copy (16+off/32) 0

def stack (v : Vex) (block : Nat) : Option Nat := do
  guard (v.rm == 4)
  match v.mode, v.tail with
  | 0, [0x84] => return 16+block
  | 2, [0x84,0,2,0,0] => return 32+block
  | 2, [0x84,0,4,0,0] => return 48+block
  | _, _ => none

/-- RBX and the iterator structure are outside the lane file. The inner
loop indexes through R8 in the update and RAX in the reduction. -/
def vector (update : Bool) (block : Nat) (r : Raw) : Option Command := do
  let ⟨v, x, w⟩ ← extended r.code
  guard (!w && block < 16)
  if v.map == 2 && v.pp == 1 && v.opcode == 0x58 then
    guard (!update && !x && v.v == 0 && rip v)
    let [a,b] := r.data | none
    guard (a < 65536 && b < 65536)
    return broadcast v.reg (a+65536*b)
  guard r.data.isEmpty
  match v.map, v.pp, v.opcode with
  | 1, 2, 0x6f =>
    guard (x == update && v.v == 0)
    if update then
      guard (v.mode == 0 && v.rm == 4 && v.tail == [0x82])
      return copy v.reg (64+block)
    return copy v.reg (← stack v block)
  | 1, 2, 0x7f =>
    guard (x == update && v.v == 0)
    return copy (← stack v block) v.reg
  | 3, 1, 0x0e =>
    let (src, mask) ← if update then do
        guard (x && v.mode == 0 && v.rm == 4)
        let [0x82,k] := v.tail | none
        pure (64+block,k)
      else do
        guard (!x && v.mode == 3)
        let [k] := v.tail | none
        pure (v.rm,k)
    let op ← match mask with
      | 0x55 => some Kind.takeLow
      | 0xaa => some Kind.takeHigh
      | _ => none
    return binary v.reg op v.v src
  | 1, 1, 0x72 =>
    guard (!x && v.mode == 3 && v.reg == 2)
    let [k] := v.tail | none
    return ⟨v.v, fun j => .binary .shr (.atLane v.rm j) (.imm k)⟩
  | 2, 1, 0x23 =>
    guard (update && x && v.rm == 4 && v.v == 0)
    -- RSI points 512 bytes into the prepared triple.
    let src ← match v.mode, v.tail with
      | 2, [0x46,0,254,255,255] => some 80
      | 2, [0x46,0,255,255,255] => some 96
      | 0, [0x46] => some 112
      | _, _ => none
    return ⟨v.reg, fun j => .binary .sext (.atLane (src+block) j) (.imm 0)⟩
  | 1, 1, 0xfe =>
    if v.mode == 3 then
      guard (!x && v.tail.isEmpty)
      return binary v.reg .add v.v v.rm
    guard (x == update)
    return binary v.reg .add v.v (← stack v block)
  | 1, 1, 0xf5 | 2, 1, 0x40 =>
    guard (!x && v.mode == 3 && v.tail.isEmpty)
    return binary v.reg (if v.map == 1 then .maddwd else .mul) v.v v.rm
  | _, _, _ => none

def spanRows (rows : List Raw) (start length : Nat) := (rows.drop start).take length
def byteCount (rows : List Raw) := (rows.map (·.code.length)).sum

/-- Only the pinned iterator projection and counted-loop scaffolding are
supported. Check both strides, bounds and relative branch destinations.
The client supplies a zero start and an end equal to the number of terms. -/
def geometry (rows : List Raw) : Bool :=
  let plain := fun i (codes : List (List Nat)) =>
    spanRows rows i codes.length == codes.map fun b => Raw.mk b []
  rows.length == 107 &&
  plain 0 [[0xc5,0xf9,0xef,0xc0]] &&
  plain 33 [[0x48,0x8b,0x46,32],[0x48,0x8b,0x4e,40],[0x48,0x39,0xc8],
    [0x0f,0x83,189,0,0,0], [0x48,0x89,0xc2],[0x48,0xc1,0xe2,9],[0x48,3,0x16],
    [0x48,0x8b,0x76,16],[0x4c,0x8d,4,0x40],[0x49,0xc1,0xe0,8],[0x4c,1,0xc6],
    [0x48,0x81,0xc6,0,2,0,0],[0x90],[0x48,0xff,0xc0],[0x45,0x31,0xc0],
    [0x66,0x2e,0x0f,0x1f,0x84,0,0,0,0,0]] &&
  plain 65 [[0x49,0x83,0xc0,8],[0x49,0x81,0xf8,128,0,0,0],[0x75,0x8b],
    [0x48,0x81,0xc2,0,2,0,0],[0x48,0x81,0xc6,0,3,0,0],[0x48,0x39,0xc8],
    [0x0f,0x85,0x64,255,255,255]] &&
  plain 88 [[0x31,0xc0]] &&
  plain 104 [[0x48,0x83,0xc0,8],[0x48,0x3d,128,0,0,0],[0x75,0xae]] &&
  byteCount (spanRows rows 37 35) == 189 &&
  byteCount (spanRows rows 49 19) + 0x8b == 256 &&
  byteCount (spanRows rows 46 26) + 0x64 == 256 &&
  byteCount (spanRows rows 91 16) + 0xae == 256

/-- The two inner loops advance by 8 from 0 to 128. The outer loop
is a fold of `step` over the supplied operand pairs. VEX.128 zeroes the
upper half on the initial VPXOR of XMM0 with itself. -/
def decode (rows : List Raw) : Option Program := do
  guard (geometry rows)
  let pre ← (spanRows rows 1 32).mapM clearSlot
  let step ← (List.range 16).mapM fun k => (spanRows rows 49 16).mapM (vector true k)
  let clear ← (spanRows rows 72 16).mapM clearSlot
  let constants ← (spanRows rows 89 2).mapM (vector false 0)
  let last ← (List.range 16).mapM fun k => (spanRows rows 91 13).mapM (vector false k)
  return ⟨broadcast 0 0 :: pre, step.flatten, clear ++ constants ++ last.flatten⟩

def layout (update finish : Bool) : Layout Nat :=
  ⟨128, 8, fun r => ((update || finish) && (r == 0 || (16 ≤ r && r < 48))) ||
    (update && 64 ≤ r && r < 128), (· < 2^32)⟩

def safe (p : Program) : Bool :=
  (layout false false).scan [] p.init && (layout true false).scan [] p.step &&
    (layout false true).scan [] p.finish

end MlKem.Object.Mac
