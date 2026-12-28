import MlKem.Object.Bytes

/-!
A restricted interpretation of the GP-register setup in the checked MAC
interval. Only the fields actually loaded from the slice iterator matter.
The two inner loops use the decoded program from MacDecode.lean.
-/
namespace MlKem.Object.Window
open Machine CryptoAutomation.Symbolic

/-- Offsets into the iterator, shift counts and contiguous-array strides. -/
structure Params where
  beginAt : Nat
  endAt : Nat
  rightAt : Nat
  leftShift : Nat
  rightShift : Nat
  bias : Nat
  leftStep : Nat
  rightStep : Nat
  deriving DecidableEq, Repr

def params (rows : List Raw) : Option Params := do
  guard (Mac.geometry rows)
  let byte : Nat → Nat → Option Nat := fun i j => rows[i]?.bind fun r => r.code[j]?
  let imm : Nat → Option Nat := fun i => do return (← byte i 3) + 256*(← byte i 4)
  return ⟨← byte 33 3, ← byte 34 3, ← byte 40 3, ← byte 38 3, ← byte 42 3,
    ← imm 44, ← imm 68, ← imm 69⟩

def pinned : Params := ⟨32,40,16,9,8,512,512,768⟩

set_option maxRecDepth 4096 in
theorem params_eq : params Image.accumulate = some pinned := by decide +kernel

abbrev Header := Nat → Address

/-- View of the four 64-bit fields read at entry. The other two qwords
in the six-qword descriptor are immaterial. The caller supplies this view. -/
def header (b : Bases) (first count : Nat) (extra : Header) : Header
  | 0 => addr b.left
  | 16 => addr b.right
  | 32 => addr first
  | 40 => addr (first+count)
  | offset => extra offset

structure Cursor where
  rax : Address
  rdx : Address
  rsi : Address
  deriving Repr, DecidableEq

def enter (q : Params) (h : Header) : Cursor :=
  let i := h q.beginAt
  ⟨i, h 0 + (i <<< q.leftShift), h q.rightAt + ((i + i * addr 2) <<< q.rightShift) + addr q.bias⟩

def advance (q : Params) (c : Cursor) : Cursor :=
  ⟨c.rax + addr 1, c.rdx + addr q.leftStep, c.rsi + addr q.rightStep⟩

def cursor (b : Bases) (i : Nat) : Cursor :=
  ⟨addr i, addr (b.a i), addr (b.b i + 512)⟩

theorem enter_eq (b : Bases) (first count : Nat) (extra : Header) :
    enter pinned (header b first count extra) = cursor b first := by
  change Cursor.mk (addr first) (addr b.left + (addr first <<< 9))
    (addr b.right + ((addr first + addr first * addr 2) <<< 8) + addr 512) = _
  have times (a n : Nat) : addr a * addr n = addr (a*n) := (BitVec.ofNat_mul a n).symm
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow,
    show BitVec.twoPow 64 9 = addr 512 by decide, show BitVec.twoPow 64 8 = addr 256 by decide,
    times, times, addr_add first, times, addr_add, addr_add, addr_add]
  simp only [cursor, Bases.a, Bases.b, show first*512 = 512*first by omega,
    show (first+first*2)*256 = 768*first by omega]

theorem advance_eq (b : Bases) (i : Nat) :
    advance pinned (cursor b i) = cursor b (i+1) := by
  simp only [advance, pinned, cursor, addr_add, Bases.a, Bases.b]
  rw [show b.left + 512*i + 512 = b.left + 512*(i+1) by omega,
    show b.right + 768*i + 512 + 768 = b.right + 768*(i+1) + 512 by omega]

/-- Unpacked sources of a YMM dword lane. RSI points into the third
prepared array, so the other two displacements are negative. -/
def source (m : Memory) (c : Cursor) (page i : Nat) : I32 :=
  if i < 128 then
    match page with
    | 0 => Mac.pack (get16 m (c.rdx + addr (4*i))) (get16 m (c.rdx + addr (4*i+2)))
    | 1 => (get16 m (c.rsi - addr 512 + addr (2*i))).setWidth 32
    | 2 => (get16 m (c.rsi - addr 256 + addr (2*i))).setWidth 32
    | 3 => (get16 m (c.rsi + addr (2*i))).setWidth 32
    | _ => 0
  else 0

theorem source_eq {b : Bases} {first : Nat} {ps : List Block} (rest : Memory)
    (v : Valid b first ps.length) {k : Nat} {p : Block} (hp : ps[k]? = some p)
    (page i : Nat) :
    source (image b first ps rest) (cursor b (first+k)) page i =
      Mac.operand p.1 p.2 page i := by
  by_cases hi : i < 128
  · match page with
    | 0 =>
      simp only [source, Mac.operand, ite_eq_left hi, dite_eq_left hi, cursor]
      rw [addr_add, addr_add,
        show 4*i+2 = 2*(2*i+1) by omega, show 4*i = 2*(2*i) by omega,
        left_word rest v hp (2*i) (by omega), left_word rest v hp (2*i+1) (by omega)]
    | 1 =>
      simp only [source, Mac.operand, ite_eq_left hi, dite_eq_left hi, cursor]
      rw [← addr_add (b.b (first+k)) 512, BitVec.add_sub_cancel, addr_add,
        right_word rest v hp i (by omega)]
      simp only [field, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    | 2 =>
      simp only [source, Mac.operand, ite_eq_left hi, dite_eq_left hi, cursor]
      rw [show b.b (first+k)+512 = b.b (first+k)+256+256 by omega,
        ← addr_add (b.b (first+k)+256) 256, BitVec.add_sub_cancel, addr_add,
        show b.b (first+k)+256+2*i = b.b (first+k)+2*(128+i) by omega,
        right_word rest v hp (128+i) (by omega)]
      simp only [field, show (128+i)/128 = 1 by omega, show (128+i)%128 = i by omega]
    | 3 =>
      simp only [source, Mac.operand, ite_eq_left hi, dite_eq_left hi, cursor]
      rw [addr_add, show b.b (first+k)+512+2*i = b.b (first+k)+2*(256+i) by omega,
        right_word rest v hp (256+i) (by omega)]
      simp only [field, show (256+i)/128 = 2 by omega, show (256+i)%128 = i by omega]
    | _+4 => simp only [source, Mac.operand, ite_eq_left hi, dite_eq_left hi]
  · simp only [source, Mac.operand, ite_eq_right hi, dite_eq_right hi]

def feed (m : Memory) (c : Cursor) (s : File I32) : File I32 := fun r j =>
  if r < 64 then s r j else source m c ((r-64)/16) ((r%16)*8+j)

theorem feed_eq {b : Bases} {first : Nat} {ps : List Block} (rest : Memory)
    (v : Valid b first ps.length) {k : Nat} {p : Block} (hp : ps[k]? = some p)
    (s : File I32) :
    feed (image b first ps rest) (cursor b (first+k)) s = Mac.feed s p.1 p.2 := by
  funext r j
  rw [feed, Mac.feed, source_eq rest v hp]

end MlKem.Object.Window
