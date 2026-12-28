import MlKem.Encode12

/-!
Restricted x86-64 encoder patterns in the linked public test client.
A row starts at the LEA after memset. Only two register allocations
occur. The decoder checks the exact round trip to instruction bytes.
The Rust reader also decodes the containing functions from their starts.
-/
namespace MlKem.Object.Encoder

abbrev Code := List (List Nat)

def tOffset : Nat → Nat
  | 2 => 0x800
  | 3 => 0
  | _ => 0x2000

def rhoOffset : Nat → Nat
  | 2 => 0xc00
  | 3 => 0x1800
  | _ => 0x2800

def le32 (n : Nat) : List Nat := [n%256, n/256%256, n/65536%256, n/16777216%256]

def lea (offset : Nat) :=
  if offset < 128 then [0x49,0x8d,0x46,offset]
  else [0x49,0x8d,0x86] ++ le32 offset

def padding (k i : Nat) : Code :=
  if i == 0 && k == 3 then []
  else if i ≥ 2 then [[0x66,0x0f,0x1f,0x44,0,0]]
  else [List.replicate (if i == 0 then 4 else 6) 0x66 ++ [0x2e,0x0f,0x1f,0x84,0,0,0,0,0]]

structure Step where
  left : Nat
  right : Nat
  high : Nat
  low : Nat
  deriving Repr, DecidableEq

structure Plan where
  input : Nat
  a : Step
  b : Step
  advance : Nat
  stride : Nat
  stop : Nat
  deriving Repr, DecidableEq

def stores (sib : Nat) (p : Step) : Code :=
  [[0x89,0xd6], [0xc1,0xe6,p.left], [0x09,0xce], [0xc1,0xea,p.right],
   [0x42,0x88,0x54,sib,p.high], [0x66,0x42,0x89,0x74,sib,p.low]]

def body (first : Bool) (p : Plan) : Code :=
  let sib := if first then 0x3c else 0x24 -- [rsp + r15] or [rsp + r12]
  [[0x0f,0xb7,0x48,0xfa], [0x0f,0xb7,0x50,0xfc]] ++ stores sib p.a ++
  [[0x0f,0xb7,0x48,0xfe], [0x0f,0xb7,0x10]] ++ stores sib p.b ++
  [[0x48,0x83,0xc0,p.advance], [0x49,0x83,if first then 0xc7 else 0xc4,p.stride],
   [0x49,0x81,if first then 0xff else 0xfc] ++ le32 p.stop, [0x75,0xb6]]

def code (k i : Nat) (p : Plan) : Code :=
  [lea p.input] ++ padding k i ++ body (i == 0) p

def expected (k i : Nat) : Plan :=
  ⟨tOffset k + 512*i + 6, ⟨12,4,10,8⟩, ⟨12,4,13,11⟩, 8, 6, 384⟩

def interval (k i : Nat) := code k i (expected k i)

def field (bs : List Nat) : Nat :=
  match bs with
  | [a,b,c,d] => a + 256*b + 65536*c + 16777216*d
  | _ => 0

private def cell (rows : Code) (i j : Nat) := (rows[i]?.getD [])[j]?.getD 256

def decode (k i : Nat) (rows : Code) : Option Plan := do
  let head :: _ := rows | none
  let start := if head.length == 4 then cell rows 0 3 else field (head.drop 3)
  let loop := rows.drop (1 + (padding k i).length)
  let step := fun r => Step.mk (cell loop (r+3) 2) (cell loop (r+5) 2)
    (cell loop (r+6) 4) (cell loop (r+7) 5)
  let p : Plan := ⟨start, step 0, step 8, cell loop 16 3, cell loop 17 3,
    field ((loop[18]?.getD []).drop 3)⟩
  guard (p.advance < 128 && p.stride < 128 && p.stop < 2^31)
  guard (rows.all (fun bs => bs.all (· < 256)) && rows == code k i p)
  return p

/-- Two MOVUPS loads and stores of the suffix. -/
def tail (src dst : Nat) : Code :=
  [[0x41,0x0f,0x10,0x86] ++ le32 src, [0x0f,0x11,0x83] ++ le32 dst,
   [0x41,0x0f,0x10,0x86] ++ le32 (src+16), [0x0f,0x11,0x83] ++ le32 (dst+16)]

def suffix (k : Nat) := tail (rhoOffset k) (384*k)

def decodeTail (rows : Code) : Option (Nat × Nat) := do
  let [a,b,_,_] := rows | none
  let src := field (a.drop 4)
  let dst := field (b.drop 3)
  guard (rows == tail src dst && src + 16 < 2^31 && dst + 16 < 2^31)
  return (src,dst)

theorem decoded {k i : Nat} (hk : 2 ≤ k) (h : k ≤ 4) (hi : i < k) :
    decode k i (interval k i) = some (expected k i) := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases ks with rfl | rfl | rfl <;> rcases is with rfl | rfl | rfl | rfl <;>
    first | omega | decide +kernel

theorem decodedTail {k : Nat} (hk : 2 ≤ k) (h : k ≤ 4) :
    decodeTail (suffix k) = some (rhoOffset k, 384*k) := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases ks with rfl | rfl | rfl <;> decide +kernel

end MlKem.Object.Encoder
