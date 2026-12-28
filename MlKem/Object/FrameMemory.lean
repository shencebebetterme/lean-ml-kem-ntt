import MlKem.Object.Bytes

/-!
Byte-level memory at the transform boundary. Addresses are natural
numbers. Frame.Valid and the geometry lemmas in FrameLayout establish
the 64-bit bounds separately. A saved register is eight arbitrary bytes.
-/
namespace MlKem.Object.Frame
open Machine
open Window (Byte low high combine)

abbrev Memory := Nat → Byte
abbrev Slot := Fin 8 → Byte

def put (m : Memory) (base size : Nat) (bytes : Memory) : Memory :=
  fun j => if base ≤ j ∧ j < base + size then bytes (j-base) else m j

theorem inside (m : Memory) (b n : Nat) (f : Memory) {j : Nat} (h : j < n) :
    put m b n f (b+j) = f j := by
  rw [put, ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem outside (m : Memory) (b n : Nat) (f : Memory) {j : Nat} (h : j < b ∨ b+n ≤ j) :
    put m b n f j = m j := by
  rw [put, ite_eq_right (by omega)]

def readSlot (m : Memory) (a : Nat) : Slot := fun i => m (a+i.val)

def storeSlot (m : Memory) (a : Nat) (v : Slot) : Memory :=
  put m a 8 (fun j => v ⟨j%8, by omega⟩)

theorem slot_eq (m : Memory) (a : Nat) (v : Slot) :
    readSlot (storeSlot m a v) a = v := by
  funext i
  rw [readSlot, storeSlot, inside _ _ _ _ i.isLt]
  exact congrArg v (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem slot_keep (m : Memory) (b n : Nat) (f : Memory) (a : Nat)
    (h : a+8 ≤ b ∨ b+n ≤ a) : readSlot (put m b n f) a = readSlot m a := by
  funext i
  rw [readSlot, readSlot, outside _ _ _ _ (by omega)]

def unpack (m : Memory) (b : Nat) : Lanes :=
  Vector.ofFn fun j => m (b+(2*j.val+1)) ++ m (b+2*j.val)

def pack (x : Lanes) (j : Nat) :=
  let w := read x (j/2)
  if j%2 == 0 then low w else high w

def write (m : Memory) (b : Nat) (x : Lanes) := put m b 512 (pack x)

theorem unpack_write (m : Memory) (b : Nat) (x : Lanes) : unpack (write m b x) b = x := by
  apply buffer_ext
  intro i hi
  rw [unpack, read_get _ hi, Vector.getElem_ofFn, write,
    inside _ _ _ _ (by omega), inside _ _ _ _ (by omega)]
  simp only [pack, show (2*i+1)/2 = i by omega, show 2*i/2 = i by omega,
    show (2*i+1)%2 = 1 by omega, show 2*i%2 = 0 by omega, BEq.rfl,
    ↓reduceIte, show (1 == (0 : Nat)) = false by decide, Bool.false_eq_true, combine]

theorem unpack_keep (m : Memory) (b n : Nat) (f : Memory) (a : Nat)
    (h : a+512 ≤ b ∨ b+n ≤ a) : unpack (put m b n f) a = unpack m a := by
  apply buffer_ext
  intro i hi
  rw [unpack, unpack, read_get _ hi, read_get _ hi,
    Vector.getElem_ofFn, Vector.getElem_ofFn, outside _ _ _ _ (by omega),
    outside _ _ _ _ (by omega)]

/-- Contract of the external routine on disjoint ranges. The call
theorem establishes disjointness before using either copy. -/
def copy (m : Memory) (dst src size : Nat) :=
  put m dst size fun i => m (src+i)

theorem copy_eq (m : Memory) (dst src : Nat) :
    unpack (copy m dst src 512) dst = unpack m src := by
  apply buffer_ext
  intro i hi
  rw [unpack, unpack, read_get _ hi, read_get _ hi, Vector.getElem_ofFn,
    Vector.getElem_ofFn, copy, inside _ _ _ _ (by omega), inside _ _ _ _ (by omega)]

end MlKem.Object.Frame
