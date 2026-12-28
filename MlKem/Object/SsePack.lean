import MlKem.Object.SseCode
import MlKem.Object.Encoder

/-!
The vectorized loop consumes eight words per iteration. Couple each step
to *two* scalar iterations, directly on the same arbitrary byte image.
This includes images that are not valid ML-KEM polynomials.
-/
namespace MlKem.Object.SsePack
open Machine PublicKey
open Encoder (Region word)

abbrev Dword := BitVec 32

/-- One dword of PAND, PSRLD, PSLLD and POR. Shifts use 32-bit lanes. -/
def lane (mask : Dword) (right left : Nat) (x y : I16) : Dword :=
  let d : Dword := y ++ x
  (d &&& mask) ||| ((d >>> right) <<< left)

def emit (d : Dword) : List Octet :=
  [d.setWidth 8, (d >>> 8).setWidth 8, (d >>> 16).setWidth 8]

theorem lane_eq (x y : I16) : lane 65535 16 12 x y = (pack x y).setWidth 32 := by
  have low : ((y ++ x : Dword) &&& (65535 : Dword)) = x.setWidth 32 := by
    rw [show (65535 : Dword) = (0#16 ++ BitVec.allOnes 16) by decide,
      BitVec.and_append, BitVec.and_zero, BitVec.and_allOnes]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
    by_cases h : i < 16
    · simp [h, show i < 32 by omega]
    · simp [h, BitVec.getLsbD_of_ge x i (by omega), show i < 32 by omega]
  have high : (y ++ x : Dword) >>> 16 = y.setWidth 32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      ite_eq_right (by omega), show 16+i-16 = i by omega]
    simp [hi]
  rw [lane, low, high, pack, BitVec.ofNat_toNat, BitVec.ofNat_toNat]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    hi, show i < 128 by omega, show i-12 < 32 by omega, show i-12 < 128 by omega,
    decide_true, Bool.true_and]

theorem emit_eq (x y : I16) : emit (lane 65535 16 12 x y) = bytes x y := by
  rw [lane_eq, emit, bytes, BitVec.setWidth_setWidth_of_le _ (by decide)]
  have shift (n : Nat) (h : n ≤ 16) :
      (((pack x y).setWidth 32 >>> n).setWidth 8) = ((pack x y) >>> n).setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show n+i < 32 by omega, decide_true, Bool.true_and]
  rw [shift 8 (by decide), shift 16 (by decide)]

def maskAt (p : Plan) (i : Nat) : Dword :=
  (BitVec.ofNat 16 (p.mask[2*i+1]?.getD 0)) ++ (BitVec.ofNat 16 (p.mask[2*i]?.getD 0))

/-- MOVD consumes the low dword. Only bits 0 and 1 of each PSHUFD
immediate affect that result. All four dwords use the same source XMM. -/
def selected (p : Plan) (m : Region) (src imm : Nat) :=
  let i := imm%4
  let a := src + 4*i
  emit (lane (maskAt p i) p.right p.left (word m a) (word m (a+2)))

def chunk (p : Plan) (m : Region) (src : Nat) :=
  selected p m src 0 ++ selected p m src p.shuffle1 ++
  selected p m src p.shuffle2 ++ selected p m src p.shuffle3

/-- Relate a SIMD iteration to two scalar chunks on the same bytes.
The old source pointer has already advanced to its fourth word. -/
theorem chunk_eq (k i : Nat) (m : Region) (src : Nat) :
    chunk (expected k i) m src =
      Encoder.chunk (Encoder.expected k i) m (src+6) ++
      Encoder.chunk (Encoder.expected k i) m (src+14) := by
  have s (imm j : Nat) (hi : imm%4 = j) (hm : maskAt (expected k i) j = 65535) :
      selected (expected k i) m src imm =
        bytes (word m (src+4*j)) (word m (src+4*j+2)) := by
    simp only [selected, hi, hm]
    exact emit_eq _ _
  rw [chunk, s 0 0 rfl (by unfold maskAt expected; dsimp; decide),
    s _ 1 (by simp [expected]) (by unfold maskAt expected; dsimp; decide),
    s _ 2 (by simp [expected]) (by unfold maskAt expected; dsimp; decide),
    s _ 3 (by simp [expected]) (by unfold maskAt expected; dsimp; decide)]
  simp only [Encoder.chunk, Encoder.expected, Encoder.packet_eq, List.append_assoc,
    show src+6-6 = src by omega, show src+6-4 = src+2 by omega,
    show src+6-2 = src+4 by omega, show src+14-6 = src+8 by omega,
    show src+14-4 = src+10 by omega, show src+14-2 = src+12 by omega]
  rfl

def loop (p : Plan) (m : Region) : Nat → Nat → Nat → Option (List Octet)
  | 0, _, _ => none
  | n+1, src, dst =>
    let endPos := dst + p.stride
    let here := chunk p m src
    if endPos = p.stop then some here
    else (loop p m n (src+p.advance) endPos).map (here ++ ·)

/-- At a twelve-byte boundary the first scalar iteration cannot exit.
The second takes exactly the same branch as the SIMD iteration.
The invariant covers early fuel exhaustion as well as success. -/
theorem loop_eq (k i : Nat) (m : Region) (n src r : Nat) :
    loop (expected k i) m n src (12*r) =
      Encoder.loop (Encoder.expected k i) m (2*n) (src+6) (12*r) := by
  induction n generalizing src r with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, loop, Encoder.loop, chunk_eq, show (expected k i).stride = 12 from rfl,
      show (expected k i).advance = 16 from rfl, show (expected k i).stop = 384 from rfl,
      show (Encoder.expected k i).stride = 6 from rfl,
      show (Encoder.expected k i).advance = 8 from rfl,
      show (Encoder.expected k i).stop = 384 from rfl, ite_eq_right (show 12*r+6 ≠ 384 by omega),
      Encoder.loop, show (Encoder.expected k i).stride = 6 from rfl,
      show (Encoder.expected k i).advance = 8 from rfl,
      show (Encoder.expected k i).stop = 384 from rfl,
      show src+6+8 = src+14 by omega, show 12*r+6+6 = 12*r+12 by omega]
    by_cases h : 12*r+12 = 384
    · rw [ite_eq_left h, ite_eq_left h, Option.map_some]
    · rw [ite_eq_right h, ite_eq_right h, ← Nat.mul_succ, ih,
        show src+14+8 = src+16+6 by omega]
      cases Encoder.loop (Encoder.expected k i) m (2*n) (src+16+6) (12*(r+1)) <;>
        simp only [Option.map_none, Option.map_some, List.append_assoc]

def execute (f : Form) (m : Region) (rows : List Raw) : Option (List Octet) := do
  let p ← decode f rows
  if p.stride = 12 then loop p m 32 p.input 0 else none

theorem execute_eq {k i : Nat} (hk : 2 ≤ k) (h : k ≤ 4) (hi : i < k) (m : Region) :
    execute (form k i) m (interval k i) =
      Encoder.execute k i m (Encoder.interval k i) := by
  rw [execute, decoded hk h hi, Encoder.execute, Encoder.decoded hk h hi]
  simp only [Bind.bind, Option.bind_some, show (expected k i).stride = 12 from rfl,
    show Encoder.ordered (Encoder.expected k i) = true from rfl, ↓reduceIte,
    show (expected k i).input = Encoder.tOffset k + 512*i from rfl,
    show (Encoder.expected k i).input = Encoder.tOffset k + 512*i + 6 from rfl]
  exact loop_eq k i m 32 (Encoder.tOffset k + 512*i) 0

end MlKem.Object.SsePack
