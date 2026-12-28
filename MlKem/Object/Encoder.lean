import MlKem.Object.EncoderCode

/-!
Execution of the two unrolled groups per packing iteration. Addresses
here are nonnegative offsets relative to R14 and RSP. The frame supplies
disjoint accessible regions and the output index starts at zero. A
successful run requires contiguous, nonoverlapping output stores.
-/
namespace MlKem.Object.Encoder
open Machine PublicKey

abbrev Region := Nat → Octet

def word (m : Region) (i : Nat) := m (i+1) ++ m i

def Reads (m : Region) (base : Nat) (x : Lanes) : Prop :=
  ∀ j, j < 256 → word m (base + 2*j) = read x j

/-- The code computes DL from the second input alone. The word stored
from SI has the two low bytes of the combined value. -/
def packet (s : Step) (x y : I16) : List Octet :=
  let ecx := x.setWidth 32
  let edx := y.setWidth 32
  let esi := (edx <<< (s.left%32)) ||| ecx
  let dl := (edx >>> (s.right%32)).setWidth 8
  [esi.setWidth 8, (esi >>> 8).setWidth 8, dl]

/-- This strength matters for refinement. No input range is needed here. -/
theorem packet_eq (lo hi : Nat) (x y : I16) :
    packet ⟨12,4,hi,lo⟩ x y = bytes x y := by
  simp only [packet, bytes, pack, BitVec.ofNat_toNat, List.cons.injEq]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi'
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show 12%32 = 12 by decide, show i < 32 by omega, show i < 128 by omega,
      show i-12 < 32 by omega, show i-12 < 128 by omega,
      decide_true, Bool.true_and]
    rw [Bool.or_comm]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 12%32 = 12 by decide,
      show 8+i < 32 by omega, show 8+i < 128 by omega,
      show 8+i-12 < 32 by omega, show 8+i-12 < 128 by omega, decide_true, Bool.true_and]
    rw [Bool.or_comm]
  · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show 4%32 = 4 by decide,
      show 4+i < 32 by omega, show 4+i < 128 by omega, show 16+i < 128 by omega, show ¬ (16+i < 12) by omega,
      BitVec.getLsbD_of_ge x (16+i) (by omega), show 16+i-12 = 4+i by omega,
      decide_true, decide_false, Bool.true_and, Bool.not_false, Bool.false_or]

def chunk (p : Plan) (m : Region) (src : Nat) :=
  packet p.a (word m (src-6)) (word m (src-4)) ++
  packet p.b (word m (src-2)) (word m src)

def pairAt (x : Lanes) (i : Nat) := bytes (read x (2*i)) (read x (2*i+1))

theorem chunk_eq {k i : Nat} {m : Region} {x : Lanes}
    (h : Reads m (tOffset k + 512*i) x) {r : Nat} (hr : r < 64) :
    chunk (expected k i) m (tOffset k + 512*i + 8*r + 6) =
      pairAt x (2*r) ++ pairAt x (2*r+1) := by
  let b := tOffset k + 512*i
  change chunk (expected k i) m (b + 8*r + 6) = _
  rw [chunk, pairAt, pairAt,
    show b + 8*r + 6 - 6 = b + 2*(2*(2*r)) by omega,
    show b + 8*r + 6 - 4 = b + 2*(2*(2*r)+1) by omega,
    show b + 8*r + 6 - 2 = b + 2*(2*(2*r+1)) by omega,
    show b + 8*r + 6 = b + 2*(2*(2*r+1)+1) by omega,
    h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]
  simp only [expected, packet_eq]

def ordered (p : Plan) :=
  p.a.low == 8 && p.a.high == 10 && p.b.low == 11 && p.b.high == 13 && p.stride == 6

/-- The back edge is JNE -74. The instruction immediately after each
six-byte output group advances the input by eight bytes. -/
def loop (p : Plan) (m : Region) : Nat → Nat → Nat → Option (List Octet)
  | 0, _, _ => none
  | n+1, src, dst =>
    let endPos := dst + p.stride
    let here := chunk p m src
    if endPos = p.stop then some here
    else (loop p m n (src+p.advance) endPos).map (here ++ ·)

theorem loop_eq {k i : Nat} {m : Region} {x : Lanes}
    (h : Reads m (tOffset k + 512*i) x) (n r : Nat)
    (hn : 0 < n) (hr : r+n = 64) :
    loop (expected k i) m n (tOffset k + 512*i + 8*r + 6) (6*r) =
      some ((List.range' (2*r) (2*n)).flatMap (pairAt x)) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [loop, chunk_eq h (by omega), Nat.mul_succ, List.range'_succ, List.range'_succ,
      List.flatMap_cons, List.flatMap_cons,
      show (expected k i).stride = 6 from rfl,
      show (expected k i).advance = 8 from rfl, show (expected k i).stop = 384 from rfl]
    by_cases done : n = 0
    · subst n
      rw [ite_eq_left (show 6*r + 6 = 384 by omega)]
      simp
    · rw [ite_eq_right (show 6*r + 6 ≠ 384 by omega)]
      have rest := ih (r+1) (by omega) (by omega)
      rw [Nat.mul_succ 8, Nat.mul_succ 6, Nat.mul_succ 2,
        show tOffset k + 512*i + (8*r+8) + 6 =
          tOffset k + 512*i + 8*r + 6 + 8 by omega] at rest
      rw [rest, Option.map_some, List.append_assoc]

def execute (k i : Nat) (m : Region) (rows : Code) : Option (List Octet) := do
  let p ← decode k i rows
  if ordered p then loop p m 64 p.input 0 else none

theorem execute_eq {k i : Nat} (hk : 2 ≤ k) (hk' : k ≤ 4) (hi : i < k)
    {m : Region} {x : Lanes} (h : Reads m (tOffset k + 512*i) x) :
    execute k i m (interval k i) = some (encode x) := by
  rw [execute, decoded hk hk' hi, encode, List.range_eq_range']
  simp only [Bind.bind, Option.bind_some, show ordered (expected k i) = true from rfl,
    ↓reduceIte, show (expected k i).input = tOffset k + 512*i + 6 from rfl]
  have final := loop_eq h 64 0 (by decide) rfl
  rw [show pairAt x = fun j => bytes (read x (2*j)) (read x (2*j+1)) from rfl] at final
  simpa only [Nat.mul_zero, Nat.add_zero, show 2*64 = 128 by decide] using final

end MlKem.Object.Encoder
