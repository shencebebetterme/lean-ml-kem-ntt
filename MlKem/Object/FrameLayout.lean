import MlKem.Object.FrameCode
import MlKem.Object.FrameMemory
import MlKem.Object.Access

/-!
The caller's RSP points to the return address. Three pushes precede
the AND and SUB. The inner sign routine consumes eight bytes for its
return, 680 for its frame and part of the 128-byte red zone.
-/
namespace MlKem.Object.Frame

structure Site where
  rsp : Nat
  src : Nat
  dst : Nat
  deriving Repr

def aligned (s : Site) := (s.rsp-24)/32*32
def bottom (inv : Bool) (s : Site) := aligned s - frame inv
def lower (inv : Bool) (s : Site) := bottom inv s - 816
def work (inv : Bool) (s : Site) := bottom inv s + workOffset inv
def temp (inv : Bool) (s : Site) := bottom inv s + (frame inv - 512)

/-- Nonempty half-open intervals [a,b), [c,d) lie on either side of one another. -/
abbrev Apart (a b c d : Nat) := b ≤ c ∨ d ≤ a

structure Valid (inv : Bool) (s : Site) : Prop where
  alignedEntry : s.rsp % 16 = 8
  room : frame inv + 816 ≤ aligned s
  stack : s.rsp + 8 < 2^64
  input : s.src + 512 ≤ 2^64
  output : s.dst + 512 ≤ 2^64
  src : Apart s.src (s.src+512) (lower inv s) (s.rsp+8)
  dst : Apart s.dst (s.dst+512) (lower inv s) (s.rsp+8)
  io : Apart s.src (s.src+512) s.dst (s.dst+512)

theorem mask (x : BitVec 64) :
    x &&& (-32 : BitVec 64) = (x >>> 5) <<< 5 := by
  rw [show (-32 : BitVec 64) = BitVec.allOnes 64 <<< 5 by decide]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes, hi, show i-5 < 64 by omega, decide_true, Bool.true_and, Bool.and_true]
  by_cases h : i < 5
  · simp [h]
  · simp [h, show 5+(i-5) = i by omega]

theorem aligned_eq {inv : Bool} {s : Site} (v : Valid inv s) :
    (BitVec.ofNat 64 (s.rsp-24) &&& (-32 : BitVec 64)).toNat = aligned s := by
  have := v.stack
  rw [mask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- Named inequalities consumed by the copy, spill and pop proofs. -/
structure Geometry (inv : Bool) (s : Site) : Prop where
  pushes : 24 ≤ s.rsp
  floor : lower inv s + 816 = bottom inv s
  frameEnd : bottom inv s + frame inv = aligned s
  saves : aligned s ≤ s.rsp-24
  start : bottom inv s ≤ work inv s
  separate : work inv s + 512 ≤ temp inv s
  endPos : temp inv s + 512 = aligned s
  stack32 : bottom inv s % 32 = 0
  data32 : work inv s % 32 = 0
  saved32 : temp inv s % 32 = 0
  callee16 : (bottom inv s - 8 - 680) % 16 = 0
  pointers : bottom inv s - 8 - 680 - 120 ≥ lower inv s
  spillTop : bottom inv s - 8 - 680 + 672 ≤ bottom inv s - 8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem geometry {inv : Bool} {s : Site} (v : Valid inv s) : Geometry inv s := by
  have space := v.room
  have al : aligned s % 32 = 0 := by unfold aligned; omega
  have room : 24 ≤ s.rsp ∧ aligned s ≤ s.rsp-24 := by
    unfold aligned at space ⊢
    omega
  have len : 1024 + workOffset inv ≤ frame inv ∧
      workOffset inv % 32 = 0 ∧ frame inv % 32 = 0 := by cases inv <;> decide
  refine ⟨room.1, ?_, ?_, room.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    have hb : bottom inv s = aligned s - frame inv := rfl
    have hl : lower inv s = bottom inv s - 816 := rfl
    have hw : work inv s = bottom inv s + workOffset inv := rfl
    have ht : temp inv s = bottom inv s + (frame inv - 512) := rfl
    omega

/-- The memcpy source and destination slices are actually disjoint. -/
theorem copies {inv : Bool} {s : Site} (v : Valid inv s) :
    Apart s.src (s.src+512) (work inv s) (work inv s+512) ∧
    Apart (work inv s) (work inv s+512) (temp inv s) (temp inv s+512) ∧
    Apart (temp inv s) (temp inv s+512) s.dst (s.dst+512) := by
  have g := geometry v
  have src := v.src
  have dst := v.dst
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := g
  unfold Apart at *
  omega

/-- Every vector destination in the checked AVX2 program above slot
15 names an aligned address that ends before the saved caller bytes. -/
theorem spill {inv : Bool} {s : Site} (v : Valid inv s)
    (pfx : List Instr) (w : Instr) (rest : List Instr)
    (h : program inv = pfx ++ w :: rest) (stack : 16 ≤ w.dst) :
    let a := bottom inv s + 32*(w.dst-16)
    a % 32 = 0 ∧ a+32 ≤ s.rsp-24 ∧ a+32 < 2^64 := by
  have limit := (Access.safe_at inv pfx w rest h).1
  have g := geometry v
  have endPos := g.frameEnd
  have saves := g.saves
  have align := g.stack32
  have := v.stack
  dsimp only
  omega

theorem fixture (inv : Bool) : Valid inv ⟨32760, 1025, 2049⟩ := by
  cases inv <;> constructor <;> decide

end MlKem.Object.Frame
