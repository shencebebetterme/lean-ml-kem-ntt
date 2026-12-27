import MlKem.Roots

/-!
AVX2 short stages. Each adjacent pair of 256-bit registers holds 32 i16
values. Each shuffle is a pullback: output lane i reads input lane p(i).
The maps below describe the lane semantics of the intrinsics, independently
of the NTT layout. No x86 instructions are executed by the proofs.
-/
namespace MlKem.AVX2

abbrev Perm := Nat → Nat

/-- Apply a 32-lane shuffle independently to eight register pairs. -/
def localize (f : Perm) (i : Nat) := 32 * (i / 32) + f (i % 32)

/-- _mm256_permute2x128_si256 with the two immediate selector bytes. -/
def halves : Perm := localize fun u =>
  let imm := if u < 16 then 0x20 else 0x31
  let half := (imm >>> (4 * ((u % 16) / 8))) &&& 3
  8 * half + u % 8

/-- Interleave the low/high parts of each 128-bit lane of both registers.
The element size in units of i16 is 4 for epi64 and 2 for epi32. -/
def unpack (d u : Nat) : Nat :=
  let src := (u % 8 / d) % 2
  let half := (u % 16) / 8
  let high := u / 16
  let pos := (u % 8 / (2*d)) * d + (u % d)
  src * 16 + half * 8 + high * 4 + pos

def quarters := localize (unpack 4)

/-- _mm256_shuffle_epi32::<0b11_01_10_00> within each 128-bit lane. -/
def shuffle32 (u : Nat) :=
  let word := (0b11011000 >>> (2 * ((u % 8) / 2))) &&& 3
  (u / 8) * 8 + word * 2 + u % 2

def split := localize (fun u => shuffle32 (unpack 2 u))
def join := localize (fun u => unpack 2 (unpack 4 u))

def packed8 := halves
def packed4 := packed8 ∘ quarters
def packed2 := packed4 ∘ split

def InBounds (p : Perm) := ∀ i, i < 256 → p i < 256

def permute {α : Type} [Inhabited α] (p : Perm) (a : Buffer α) : Buffer α :=
  Vector.ofFn fun i => read a (p i)

theorem read_permute {α : Type} [Inhabited α] (p : Perm) (a : Buffer α)
    {i : Nat} (hi : i < 256) : read (permute p a) i = read a (p i) := by
  rw [permute, read_get _ hi, Vector.getElem_ofFn]

theorem permute_comp {α : Type} [Inhabited α] (p q : Perm) (a : Buffer α) (hq : InBounds q) :
    permute q (permute p a) = permute (p ∘ q) a := by
  apply buffer_ext
  intro i hi
  rw [read_permute _ _ hi, read_permute _ _ (hq i hi), read_permute _ _ hi]
  rfl

theorem permute_undo {α : Type} [Inhabited α] (p q r : Perm) (a : Buffer α)
    (hq : InBounds q) (h : ∀ i, i < 256 → p (q i) = r i) :
    permute q (permute p a) = permute r a := by
  apply buffer_ext
  intro i hi
  rw [read_permute _ _ hi, read_permute _ _ (hq i hi), h _ hi, read_permute _ _ hi]

set_option maxRecDepth 4096 in
theorem shuffle_table : ∀ i, i < 256 →
    halves i < 256 ∧ quarters i < 256 ∧ split i < 256 ∧ join i < 256 ∧
    halves (halves i) = i ∧ quarters (quarters i) = i ∧
    split (join i) = i ∧ join (split i) = i := by
  apply check_range
  decide +kernel

variable {α : Type} [Inhabited α]

theorem shuffle4 (x : Buffer α) : permute quarters (permute packed8 x) = permute packed4 x :=
  permute_comp _ _ _ (fun i hi => (shuffle_table i hi).2.1)

theorem shuffle2 (x : Buffer α) : permute split (permute packed4 x) = permute packed2 x :=
  permute_comp _ _ _ (fun i hi => (shuffle_table i hi).2.2.1)

theorem restore4 (x : Buffer α) : permute join (permute packed2 x) = permute packed4 x := by
  apply permute_undo _ _ _ _ (fun i hi => (shuffle_table i hi).2.2.2.1)
  intro i hi
  exact congrArg packed4 (shuffle_table i hi).2.2.2.2.2.2.1

theorem restore8 (x : Buffer α) : permute quarters (permute packed4 x) = permute packed8 x := by
  apply permute_undo _ _ _ _ (fun i hi => (shuffle_table i hi).2.1)
  intro i hi
  exact congrArg packed8 (shuffle_table i hi).2.2.2.2.2.1

theorem restore (x : Buffer α) : permute halves (permute packed8 x) = x := by
  apply buffer_ext
  intro i hi
  rw [read_permute _ _ hi, read_permute _ _ (shuffle_table i hi).1, packed8,
    (shuffle_table i hi).2.2.2.2.1]

end MlKem.AVX2
