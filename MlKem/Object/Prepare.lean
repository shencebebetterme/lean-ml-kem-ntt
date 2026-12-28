import CryptoAutomation.Access
import CryptoAutomation.Replay
import MlKem.Object.ProductData
import MlKem.Machine.Product

/-!
Decode the arithmetic interval of `PreparedNtt::new::new_avx2`. The
counted loop reads two vectors of adjacent pairs, separates the even and
odd words, then writes three streams of Montgomery products.
-/
namespace MlKem.Object
open CryptoAutomation.Symbolic Machine

namespace Decode

/-- Retain W and the SIB index extension, both absent in the NTT cores. -/
structure Extended where
  v : Vex
  x : Bool
  w : Bool

def extended (code : List Nat) : Option Extended := do
  match code with
  | 0xc4 :: p :: q :: rest =>
    guard (p < 256 && q < 256)
    let v ← vex (0xc4 :: (p ||| 64) :: (q%128) :: rest)
    return ⟨v, p / 64 % 2 == 0, q ≥ 128⟩
  | _ => return ⟨← vex code, false, false⟩

end Decode

namespace Prepare
open Decode

/-- A VPSHUFB mask may select individual bytes. These masks preserve
whole little-endian pairs, without the high-bit zeroing mode. The low
nibble addresses a byte within the current 128-bit half. -/
def paired (m : Nat) : Bool :=
  let lo := m%256
  let hi := m/256
  lo < 128 && hi < 128 && lo%2 == 0 && hi%16 == lo%16+1

def selectByte (mask : List Nat) (j : Nat) : Nat :=
  j/8*8 + (mask[j]?.getD 0)%16/2

def shuffleWord (high : Bool) (k j : Nat) : Nat :=
  if (j/4%2 == 1) == high then j/4*4 + k/4^(j%4)%4 else j

structure Tables where
  mask : List Nat
  factor : List Nat
  companion : List Nat

def setup (rows : List Raw) : Option (Tables × List Instr) := do
  let [mask, a, b, c, factor, companion, pad] := rows | none
  guard (mask.code == [0xc5,0xfd,0x6f,5,0,0,0,0] && mask.data.length == 16 &&
    mask.data.all paired)
  guard (a.code == [0xc4,0xe2,0x7d,0x79,0x0d,0,0,0,0] &&
    b.code == [0xc4,0xe2,0x7d,0x79,0x15,0,0,0,0] &&
    c.code == [0xc4,0xe2,0x7d,0x79,0x1d,0,0,0,0])
  guard (factor.code == [0x48,0x8d,5,0,0,0,0] && factor.data.length == 128 &&
    companion.code == [0x48,0x8d,0x0d,0,0,0,0] && companion.data.length == 128 &&
    pad.code == [0x0f,0x1f,0x40,0] && pad.data.isEmpty)
  let constants ← [a,b,c].mapM (Decode.one false none)
  let init : Instr := ⟨0, fun j => .copy (.imm (mask.data[j]?.getD 0))⟩
  return (⟨mask.data, factor.data, companion.data⟩, init :: constants)

def vector (t : Tables) (block : Nat) (row : Raw) : Option Instr := do
  guard (row.data.isEmpty && block < 8)
  let ⟨v, x, w⟩ ← extended row.code
  match v.map, v.pp, v.opcode with
  | 1, 2, 0x6f =>
    -- [rbx + r15*2 + disp] where R15 advances by 32 bytes.
    guard (x && !w && v.rm == 4 && v.v == 0)
    let d ← match v.mode, v.tail with
      | 0, [0x7b] => some 0
      | 1, [0x7b,32] => some 1
      | _, _ => none
    return ⟨v.reg, fun j => .copy (.atLane (16+2*block+d) j)⟩
  | 1, 2, 0x7f =>
    guard (x && !w && v.rm == 12 && v.v == 0)
    let d ← match v.mode, v.tail with
      | 0, [0x3e] => some 0
      | 2, [0x3e,0,1,0,0] => some 8
      | 2, [0x3e,0,2,0,0] => some 16
      | _, _ => none
    return ⟨32+d+block, fun j => .copy (.atLane v.reg j)⟩
  | 1, 3, 0x70 | 1, 2, 0x70 =>
    guard (!x && !w && v.mode == 3 && v.v == 0)
    let [k] := v.tail | none
    return ⟨v.reg, fun j => .copy (.atLane v.rm (shuffleWord (v.pp == 2) k j))⟩
  | 3, 1, 0 | 3, 1, 1 =>
    guard (!x && w && v.mode == 3 && v.v == 0)
    let [k] := v.tail | none
    return ⟨v.reg, fun j => .copy (.atLane v.rm ((k/4^(j/4)%4)*4+j%4))⟩
  | 2, 1, 0 =>
    -- YMM0 is fixed by setup. Decode rejects every body write to it.
    guard (!x && !w && v.mode == 3 && v.rm == 0 && v.tail.isEmpty)
    return ⟨v.reg, fun j => .copy (.atLane v.v (selectByte t.mask j))⟩
  | 1, 1, 0xe5 | 1, 1, 0xd5 =>
    guard (!x && !w)
    if v.mode == 3 then return ← Decode.one false none row
    guard (v.mode == 0 && v.rm == 12)
    let table ← match v.tail with
      | [0x07] => some t.factor
      | [0x0f] => some t.companion
      | _ => none
    return arith v (if v.opcode == 0xe5 then .high else .low)
      (fun j => .imm (table[16*block+j]?.getD 0))
  | 1, 1, 0xf9 | 1, 0, 0xc6 | 3, 1, 2 =>
    guard (!x && !w && v.mode == 3)
    Decode.one false none row
  | _, _, _ => none

def decode (rows : List Raw) : Option (List Instr) := do
  let (t, init) ← setup (rows.take 7)
  let body := (rows.drop 7).take 27
  let [⟨[0x49,0x83,0xc7,32],[]⟩, ⟨[0x49,0x81,0xff,0,1,0,0],[]⟩,
    ⟨[0x0f,0x85,d,255,255,255],[]⟩] := rows.drop 34 | none
  guard (d < 256 && (body.map (·.code.length)).sum + 17 + d == 256)
  -- R15 starts at zero, adds 32 and exits at 256. No counter wrap.
  let rounds ← (List.range 8).mapM fun i => body.mapM (vector t i)
  guard (rounds.flatten.all fun w => w.dst != 0)
  return init ++ rounds.flatten

def layout : Layout Nat := ⟨56, 16, fun i => 16 ≤ i && i < 32, (· < 65536)⟩

def expected (j : Nat) (b : I16) : Formula.Tree Nat Op :=
  let a := Term.ref (16+j/16, j%16)
  .bin .sub (.bin .high a (.lit b.toNat))
    (.bin .high (.bin .low a (.lit (b*qinv).toNat)) (.lit 3329))

def check (p : List Instr) : Bool :=
  let s := Formula.simulate 16 p
  (List.range 128).all fun i =>
    let r := i/16
    let j := i%16
    let test := fun slot t => (s.read (slot+r) j).matchesWith (fun _ => false) t
    test 32 (expected (2*i) (mont 65536)) &&
    test 40 (expected (2*i+1) (mont 65536)) &&
    test 48 (expected (2*i+1) (mont (baseFactor i * 65536)))

def input (x : Lanes) (scratch : File I16) : File I16 := fun r j =>
  if 16 ≤ r ∧ r < 32 ∧ j < 16 then read x ((r-16)*16+j) else scratch r j

theorem value (x : Lanes) (scratch : File I16) (i : Nat) (hi : i < 256) (b : I16) :
    Formula.value words (input x scratch) (expected i b) = fqmul (read x i) b := by
  simp only [Formula.value, expected, Term.eval, words, BitVec.ofNat_toNat, input]
  rw [ite_eq_left (by omega), show (16+i/16-16)*16+i%16 = i by omega]
  rfl

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
set_option Elab.async false

theorem decoded : (decode Image.prepare).isSome := by decide +kernel

def program := (decode Image.prepare).get decoded

theorem scanned : layout.scan [] program = true := by decide +kernel
theorem checked : check program = true := by decide +kernel

def execute (x : Lanes) (scratch : File I16) : Vector Prepared 128 :=
  let state := Replay.execute 16 words (input x scratch) program
  Vector.ofFn fun i => ⟨state.read (32+i.val/16) (i.val%16), state.read (40+i.val/16) (i.val%16),
    state.read (48+i.val/16) (i.val%16)⟩

theorem correct (x : Lanes) (scratch : File I16) (i : Nat) (hi : i < 128) :
    (execute x scratch)[i] = prepare (baseFactor i) (coord x i) := by
  have h := checked
  unfold check at h
  have rows := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at rows
  have comm : Commutes words (fun _ => false) := by intro o ho; contradiction
  have a := Formula.output comm (input x scratch) rows.1.1
  have b := Formula.output comm (input x scratch) rows.1.2
  have c := Formula.output comm (input x scratch) rows.2
  rw [value _ _ _ (by omega)] at a b c
  rw [execute, Vector.getElem_ofFn, Replay.read_execute, a, b, c]
  rfl

end Prepare
end MlKem.Object
