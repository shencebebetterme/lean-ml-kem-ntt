import MlKem.AVX2.Routing

/-!
Compose the actual AVX2 permutations around lane-wise arithmetic. These
routing theorems apply to any lane type and block-dependent pair operation.
-/
namespace MlKem.AVX2
variable {α : Type} [Inhabited α]
abbrev Op (α : Type) := Stage → Nat → α × α → α × α

def forwardLong (f : Op α) (x : Buffer α) : Buffer α :=
  let x := applyRoute (long 8) (f .l128) x
  let x := applyRoute (long 4) (f .l64) x
  let x := applyRoute (long 2) (f .l32) x
  applyRoute (long 1) (f .l16) x

def forwardShort (f : Op α) (x : Buffer α) : Buffer α :=
  let x := applyRoute (short 8) (f .l8) (permute packed8 x)
  let x := applyRoute (short 4) (f .l4) (permute quarters x)
  let x := applyRoute (short 2) (f .l2) (permute split x)
  permute halves (permute quarters (permute join x))

def inverseShort (f : Op α) (x : Buffer α) : Buffer α :=
  let x := permute split (permute quarters (permute packed8 x))
  let x := applyRoute (short 2) (f .l2) x
  let x := applyRoute (short 4) (f .l4) (permute join x)
  let x := applyRoute (short 8) (f .l8) (permute quarters x)
  permute halves x

def inverseLong (f : Op α) (x : Buffer α) : Buffer α :=
  let x := applyRoute (long 1) (f .l16) x
  let x := applyRoute (long 2) (f .l32) x
  let x := applyRoute (long 4) (f .l64) x
  applyRoute (long 8) (f .l128) x

def single (f : Op α) (s : Stage) (x : Buffer α) := s.layer (f s) x

theorem forwardLong_eq (f : Op α) (x : Buffer α) :
    forwardLong f x =
      single f .l16 (single f .l32 (single f .l64 (single f .l128 x))) := by
  simp only [forwardLong, long_correct route128, long_correct route64,
    long_correct route32, long_correct route16, single]

theorem forwardShort_eq (f : Op α) (x : Buffer α) :
    forwardShort f x = single f .l2 (single f .l4 (single f .l8 x)) := by
  simp only [forwardShort, applyRoute_correct route8, shuffle4, applyRoute_correct route4,
    shuffle2, applyRoute_correct route2, restore4, restore8, restore, single]

theorem inverseShort_eq (f : Op α) (x : Buffer α) :
    inverseShort f x = single f .l8 (single f .l4 (single f .l2 x)) := by
  simp only [inverseShort, shuffle4, shuffle2, applyRoute_correct route2, restore4,
    applyRoute_correct route4, restore8, applyRoute_correct route8, restore, single]

theorem inverseLong_eq (f : Op α) (x : Buffer α) :
    inverseLong f x =
      single f .l128 (single f .l64 (single f .l32 (single f .l16 x))) := by
  simp only [inverseLong, long_correct route128, long_correct route64,
    long_correct route32, long_correct route16, single]

end MlKem.AVX2
