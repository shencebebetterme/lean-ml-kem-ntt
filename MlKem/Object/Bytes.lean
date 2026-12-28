import MlKem.Object.Mac

/-!
A byte model for the two input arrays of accumulate_avx2. The right
operand contains three successive 128-word arrays. The rest of the
address space is arbitrary. Header fields and stack have separate views.
-/
namespace MlKem.Object.Window
open Machine

abbrev Address := BitVec 64
abbrev Byte := BitVec 8
abbrev Memory := Address → Byte
abbrev Pair := Lanes × Lanes
abbrev Block := Lanes × Mac.PreparedBuffer

def addr (n : Nat) := BitVec.ofNat 64 n

theorem addr_add (n m : Nat) : addr n + addr m = addr (n+m) :=
  (BitVec.ofNat_add n m).symm

theorem addr_value {n : Nat} (h : n < 2^64) : (addr n).toNat = n :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt h)

def low (x : I16) : Byte := x.setWidth 8
def high (x : I16) : Byte := (x >>> 8).setWidth 8

theorem combine (x : I16) : high x ++ low x = x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  rw [BitVec.getLsbD_append]
  split
  next h => simp [low, h]
  next h =>
    simp only [high, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show j-8 < 8 by omega, decide_true, Bool.true_and, show 8+(j-8) = j by omega]

def get16 (m : Memory) (a : Address) : I16 := m (a + addr 1) ++ m a

structure Bases where
  left : Nat
  right : Nat
  deriving Repr

def Bases.a (b : Bases) (i : Nat) := b.left + 512*i
def Bases.b (b : Bases) (i : Nat) := b.right + 768*i

/-- The two active slices fit in the address space and do not overlap.
The proof works with either order and does not require alignment. -/
structure Valid (b : Bases) (first count : Nat) : Prop where
  limit : first + count < 2^64
  left : b.a (first+count) < 2^64
  right : b.b (first+count) < 2^64
  separate : b.a (first+count) ≤ b.b first ∨ b.b (first+count) ≤ b.a first

/-- A concrete layout for all ML-KEM ranks, including a skipped prefix. -/
theorem example_layout {k : Nat} (hk : k ≤ 4) : Valid ⟨4096,16384⟩ 3 k := by
  constructor <;> simp [Bases.a, Bases.b] <;> omega

def block (p : Pair) : Block := (p.1, Prepare.execute p.2 (fun _ _ => 0))

def field (p : Block) (idx : Nat) : I16 :=
  let term := p.2[idx%128]'(Nat.mod_lt _ (by decide))
  match idx/128 with
  | 0 => term.b0
  | 1 => term.b1
  | 2 => term.b1Gamma
  | _ => 0

def element (ps : List Block) (right : Bool) (offset : Nat) : Byte :=
  let size := if right then 768 else 512
  match ps[offset/size]? with
  | none => 0
  | some p =>
    let j := (offset%size)/2
    let x := if right then field p j else read p.1 j
    if offset%2 == 0 then low x else high x

def image (b : Bases) (first : Nat) (ps : List Block) (rest : Memory) : Memory := fun a =>
  let n := a.toNat
  if b.a first ≤ n ∧ n < b.a (first+ps.length) then
    element ps false (n - b.a first)
  else if b.b first ≤ n ∧ n < b.b (first+ps.length) then
    element ps true (n - b.b first)
  else rest a

theorem left_byte {b : Bases} {first : Nat} {ps : List Block} (rest : Memory)
    (v : Valid b first ps.length) {k : Nat} {p : Block} (hp : ps[k]? = some p)
    (j : Nat) (hj : j < 512) :
    image b first ps rest (addr (b.a (first+k)+j)) =
      if j%2 == 0 then low (read p.1 (j/2)) else high (read p.1 (j/2)) := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hp
  have hl := v.left
  unfold Bases.a at hl ⊢
  have hm : b.left + 512 * (first + k) + j < 2^64 := by omega
  simp only [image, Bases.a, addr_value hm, ite_eq_left (by omega :
    b.left + 512*first ≤ b.left+512*(first+k)+j ∧
      b.left+512*(first+k)+j < b.left+512*(first+ps.length))]
  rw [show b.left + 512*(first+k) + j - (b.left + 512*first) = 512*k+j by omega]
  simp only [element, Bool.false_eq_true, ↓reduceIte, show (512*k+j)/512 = k by omega,
    hp, show (512*k+j)%512 = j by omega, show (512*k+j)%2 = j%2 by omega]

theorem right_byte {b : Bases} {first : Nat} {ps : List Block} (rest : Memory)
    (v : Valid b first ps.length) {k : Nat} {p : Block} (hp : ps[k]? = some p)
    (j : Nat) (hj : j < 768) :
    image b first ps rest (addr (b.b (first+k)+j)) =
      if j%2 == 0 then low (field p (j/2)) else high (field p (j/2)) := by
  obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.mp hp
  have hr := v.right
  have hs := v.separate
  unfold Bases.a Bases.b at hs
  unfold Bases.b at hr ⊢
  let n := b.right + 768*(first+k) + j
  have hm : n < 2^64 := by unfold n; omega
  have ha : ¬ (b.a first ≤ n ∧ n < b.a (first+ps.length)) := by
    unfold n Bases.a; omega
  have hb : b.b first ≤ n ∧ n < b.b (first+ps.length) := by
    unfold n Bases.b; omega
  rw [image, addr_value hm, ite_eq_right ha, ite_eq_left hb]
  rw [show n - b.b first = 768*k+j by unfold n Bases.b; omega]
  simp only [element, ↓reduceIte, show (768*k+j)/768 = k by omega,
    hp, show (768*k+j)%768 = j by omega, show (768*k+j)%2 = j%2 by omega]

theorem left_word {b : Bases} {first : Nat} {ps : List Block} (rest : Memory)
    (v : Valid b first ps.length) {k : Nat} {p : Block} (hp : ps[k]? = some p)
    (j : Nat) (hj : j < 256) :
    get16 (image b first ps rest) (addr (b.a (first+k)+2*j)) = read p.1 j := by
  rw [get16, addr_add, Nat.add_assoc,
    left_byte rest v hp (2*j+1) (by omega), left_byte rest v hp (2*j) (by omega)]
  simp only [show (2*j+1)%2 = 1 by omega, show (2*j)%2 = 0 by omega,
    show (2*j+1)/2 = j by omega, show (2*j)/2 = j by omega]
  exact combine _

theorem right_word {b : Bases} {first : Nat} {ps : List Block} (rest : Memory)
    (v : Valid b first ps.length) {k : Nat} {p : Block} (hp : ps[k]? = some p)
    (j : Nat) (hj : j < 384) :
    get16 (image b first ps rest) (addr (b.b (first+k)+2*j)) = field p j := by
  rw [get16, addr_add, Nat.add_assoc,
    right_byte rest v hp (2*j+1) (by omega), right_byte rest v hp (2*j) (by omega)]
  simp only [show (2*j+1)%2 = 1 by omega, show (2*j)%2 = 0 by omega,
    show (2*j+1)/2 = j by omega, show (2*j)/2 = j by omega]
  exact combine _

end MlKem.Object.Window
