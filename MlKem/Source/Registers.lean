import MlKem.AVX2.Routing
import MlKem.Machine.Tables
import MlKem.Machine.Butterfly

/-!
Interpret AVX2 data movement on lane origins. A register contains sixteen
labels. Each points into the two input registers or denotes a zero fill.
The generated shuffle functions compose these operations directly.
-/

namespace MlKem.Source.Simd
open Machine AVX2

abbrev Register := Fin 16 → Option (Fin 32)
abbrev Shuffle := Register → Register → Register × Register

/-- Select a half independently for each 128-bit output. Each nibble
has two selector bits and a zero-fill bit. -/
def _mm256_permute2x128_si256 (imm : Nat) (a b : Register) : Register := fun j =>
  let sel := if j.val < 8 then imm % 16 else imm / 16 % 16
  let k := 8 * (sel % 2) + j.val % 8
  if sel ≥ 8 then none else (if sel % 4 < 2 then a else b) ⟨k, by omega⟩

/-- Each group of two i16 lanes stays in the same 128-bit half. -/
def _mm256_shuffle_epi32 (mask : Nat) (a : Register) : Register := fun j =>
  let word := (mask / 4 ^ (j.val / 2 % 4)) % 4
  let k := 8 * (j.val / 8) + 2 * word + j.val % 2
  a ⟨k, by omega⟩

/-- Interleave chunks of size two or four, within either half of the
register. The high variants start four words further into each half. -/
private def interleave (d : Nat) (hd : d = 2 ∨ d = 4) (high : Bool)
    (a b : Register) : Register := fun j =>
  let k := 8 * (j.val / 8) + (if high then 4 else 0) +
    (j.val % 8 / (2 * d)) * d + (j.val % d)
  (if j.val % (2*d) < d then a else b) ⟨k, by
    unfold k
    rcases hd with rfl | rfl <;> split <;> omega⟩

def _mm256_unpacklo_epi32 := interleave 2 (Or.inl rfl) false
def _mm256_unpackhi_epi32 := interleave 2 (Or.inl rfl) true
def _mm256_unpacklo_epi64 := interleave 4 (Or.inr rfl) false
def _mm256_unpackhi_epi64 := interleave 4 (Or.inr rfl) true

def origin (op : Shuffle) (i : Nat) : Option Nat :=
  let a : Register := fun j => some ⟨j.val, by omega⟩
  let b : Register := fun j => some ⟨16 + j.val, by omega⟩
  let out := op a b
  let reg := if i % 32 < 16 then out.1 else out.2
  (reg (Fin.ofNat 16 i)).map fun j => 32 * (i / 32) + j.val

def rearrange (op : Shuffle) (x : Lanes) : Lanes :=
  Vector.ofFn fun i =>
    match origin op i.val with
    | some j => read x j
    | none => 0

theorem rearrange_eq (op : Shuffle) (p : Perm)
    (h : ∀ i, i < 256 → origin op i = some (p i)) (x : Lanes) :
    rearrange op x = permute p x := by
  apply buffer_ext
  intro i hi
  rw [read_permute _ _ hi, rearrange, read_get _ hi, Vector.getElem_ofFn]
  simp only [h i hi]

/-- Physical state and the registers captured immediately after each
butterfly stage. Pure shuffles and the inverse midpoint leave no snapshot. -/
structure Run where
  lanes : Lanes
  trace : Array Lanes := #[]

def shuffle (f : Shuffle) (r : Run) : Run := {r with lanes := rearrange f r.lanes}

def centerLanes (f : I16 → I16) (r : Run) : Run := {r with lanes := r.lanes.map f}

def twiddle (i : Nat) : I16 × I16 :=
  let z := mont (factor i)
  (z, z * qinv)

abbrev Butterfly := I16 → I16 → I16 × I16 → I16 × I16

def layer (route : Nat → Route) (f : Butterfly) (first : Nat) (descending : Bool)
    (r : Run) : Run :=
  let pair := fun (b : Nat) (p : I16 × I16) =>
    f p.1 p.2 (twiddle (if descending then first - b else first + b))
  let y := applyRoute route pair r.lanes
  ⟨y, r.trace.push y⟩

end MlKem.Source.Simd
