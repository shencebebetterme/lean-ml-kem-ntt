import MlKem.Object.Decode
import MlKem.Object.EncoderCode

/-!
Pinned Rust 1.95.0 packing loops. An interval here is the row's pointer
setup, counter zeroing, optional mask load and loop, in code order.
Intervening client code is outside this local model. The independent
reader locates each piece in the full linked function.
-/
namespace MlKem.Object.SsePack
open Encoder (le32 field tOffset)

inductive Form where
  | first  -- RBX = RSI + offset. R15 counts output bytes.
  | zero   -- RAX = R14 for the first row at rank 3. RBX counts.
  | later  -- RBX = R14 + offset. R12 counts. XMM2 holds the mask.
  deriving DecidableEq, Repr

def form (k i : Nat) : Form :=
  if i == 0 then (if k == 3 then .zero else .first) else .later

structure Plan where
  input : Nat
  mask : List Nat
  right : Nat
  left : Nat
  shuffle1 : Nat
  shuffle2 : Nat
  shuffle3 : Nat
  stride : Nat
  advance : Nat
  stop : Nat
  deriving DecidableEq, Repr

def expected (k i : Nat) : Plan :=
  ⟨tOffset k + 512*i, [65535,0,65535,0,65535,0,65535,0],
    16, 12, 0x55, 0xee, 0xff, 12, 16, 384⟩

private def op (xs : List Nat) : Raw := ⟨xs, []⟩

def setup (f : Form) (p : Plan) : List Raw :=
  match f with
  | .first => [op ([0x48,0x8d,0x9e] ++ le32 p.input), op [0x45,0x31,0xff]]
  | .zero => [op [0x31,0xdb], op [0x4c,0x89,0xf0]]
  | .later => [op ([0x49,0x8d,0x9e] ++ le32 p.input), op [0x45,0x31,0xe4],
               ⟨[0x66,0x0f,0x6f,0x15,0,0,0,0], p.mask⟩]

/-- MOVD, PSHUFD, MOVD. Only the low dword of each shuffle is consumed. -/
def extract (f : Form) (p : Plan) : List Raw :=
  let short := f == .zero
  [op [0x66,0x0f,0x7e,if short then 0xc1 else 0xc0],
   op [0x66,0x0f,0x70,0xc8,p.shuffle1], op [0x66,0x0f,0x7e,if short then 0xca else 0xc9],
   op [0x66,0x0f,0x70,0xc8,p.shuffle2], op [0x66,0x0f,0x7e,if short then 0xce else 0xca],
   op [0x66,0x0f,0x70,0xc0,p.shuffle3], op [0x66,0x0f,0x7e,if short then 0xc7 else 0xc6]]

/-- Each output dword supplies a 16-bit store and a separate high byte. -/
private def stores (f : Form) (reg offset : Nat) : List Raw :=
  let sib := match f with | .zero => 0x1c | .first => 0x3c | .later => 0x24
  let rex := if f == .zero then [] else [0x42]
  let byte := if f == .zero && reg ≥ 4 then [0x40] else rex
  [op ([0x66] ++ rex ++ [0x89,0x44+8*reg,sib,offset]),
   op [0xc1,0xe8+reg,16],
   op (byte ++ [0x88,0x44+8*reg,sib,offset+2])]

def latch (f : Form) (p : Plan) : List Raw :=
  let rex := if f == .zero then 0x48 else 0x49
  let reg := match f with | .zero => 3 | .first => 7 | .later => 4
  let jump := match f with
    | .zero => [0x75,0x80]
    | .first => [0x0f,0x85,0x76,0xff,0xff,0xff]
    | .later => [0x0f,0x85,0x7a,0xff,0xff,0xff]
  [op [rex,0x83,0xc0+reg,p.stride], op [0x48,0x83,if f == .zero then 0xc0 else 0xc3,p.advance],
   op ([rex,0x81,0xf8+reg] ++ le32 p.stop), op jump]

def body (f : Form) (p : Plan) : List Raw :=
  let mask := if f == .later then op [0x66,0x0f,0xdb,0xca]
              else Raw.mk [0x66,0x0f,0xdb,0x0d,0,0,0,0] p.mask
  let (a,b,c,d) := if f == .zero then (1,2,6,7) else (0,1,2,6)
  [op [0xf3,0x0f,0x6f,if f == .zero then 0 else 3], op [0x66,0x0f,0x6f,0xc8], mask,
   op [0x66,0x0f,0x72,0xd0,p.right], op [0x66,0x0f,0x72,0xf0,p.left],
   op [0x66,0x0f,0xeb,0xc1]] ++ extract f p ++
  stores f a 8 ++ stores f b 11 ++ stores f c 14 ++ stores f d 17 ++ latch f p

def code (f : Form) (p : Plan) := setup f p ++ body f p

def interval (k i : Nat) := code (form k i) (expected k i)

private def atRow (rs : List Raw) (i : Nat) := rs[i]?.getD ⟨[],[]⟩

def decode (f : Form) (rows : List Raw) : Option Plan := do
  let input := if f == .zero then 0 else field ((atRow rows 0).code.drop 3)
  let loop := rows.drop (if f == .later then 3 else 2)
  let mask := if f == .later then (atRow rows 2).data else (atRow loop 2).data
  let byte := fun i j => (atRow loop i).code[j]?.getD 256
  let p : Plan := ⟨input, mask, byte 3 4, byte 4 4, byte 7 4, byte 9 4, byte 11 4,
    byte 25 3, byte 26 3, field ((atRow loop 27).code.drop 3)⟩
  guard (p.input < 2^31 && p.advance < 128 && p.stride < 128 && p.stop < 2^31)
  guard (mask.length == 8 && mask.all (· < 65536))
  guard (rows.all (fun r => r.code.all (· < 256)) && rows == code f p)
  return p

theorem decoded {k i : Nat} (hk : 2 ≤ k) (h : k ≤ 4) (hi : i < k) :
    decode (form k i) (interval k i) = some (expected k i) := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases ks with rfl | rfl | rfl <;> rcases is with rfl | rfl | rfl | rfl <;>
    first | omega | decide +kernel

end MlKem.Object.SsePack
