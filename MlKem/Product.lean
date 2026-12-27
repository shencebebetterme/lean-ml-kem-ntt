import MlKem.Shift

/-!
Independent coefficient specification and the multiplication theorem.
The specification has exactly 256 schoolbook products per output coefficient,
using a negative sign on wraparound. It mentions no twiddles or transforms.
-/

namespace MlKem

def sum (f : Nat → F) : Nat → F
  | 0 => 0
  | n + 1 => sum f n + f n

def partialProduct (a b : Poly) (n : Nat) : Poly :=
  Vector.ofFn fun i => sum (fun j => read a j * rotatedCoeff b j i.val) n

def schoolbook (a b : Poly) := partialProduct a b 256

theorem schoolbook_coeff (a b : Poly) {i : Nat} (hi : i < 256) :
    read (schoolbook a b) i =
      sum (fun j => read a j * (if j ≤ i then read b (i-j) else -read b (256+i-j))) 256 := by
  rw [schoolbook, partialProduct, read_get _ hi, Vector.getElem_ofFn]
  rfl

def baseMul (g : F) (p q : F × F) : F × F :=
  (p.1*q.1 + g*p.2*q.2, p.1*q.2 + p.2*q.1)

def coord {α : Type} [Inhabited α] (x : Buffer α) (i : Nat) := (read x (2*i), read x (2*i+1))

def assemble {α : Type} (f : Nat → α × α) : Buffer α :=
  Vector.ofFn fun j =>
    let v := f (j.val / 2)
    if j.val % 2 = 0 then v.1 else v.2

theorem assemble_coord {α : Type} [Inhabited α] (f : Nat → α × α) {i : Nat} (hi : i < 128) :
    coord (assemble f) i = f i := by
  unfold coord assemble
  rw [read_get _ (by omega), read_get _ (by omega), Vector.getElem_ofFn, Vector.getElem_ofFn]
  simp [Nat.mul_add_div (by decide : 2 > 0), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem coord_ext {α : Type} [Inhabited α] {x y : Buffer α} (h : ∀ i, i < 128 → coord x i = coord y i) : x = y := by
  apply buffer_ext
  intro j hj
  have he := h (j/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · have eq := congrArg Prod.fst he
    simp only [coord, show 2 * (j / 2) = j by omega] at eq
    exact eq
  · have eq := congrArg Prod.snd he
    simp only [coord, show 2 * (j / 2) + 1 = j by omega] at eq
    exact eq

theorem coord_map {α β : Type} [Inhabited α] [Inhabited β] (f : α → β)
    (x : Buffer α) {i : Nat} (hi : i < 128) :
    coord (x.map f) i = Prod.map f f (coord x i) := by
  rw [coord, read_map _ _ (by omega), read_map _ _ (by omega)]
  rfl

/-- Algorithms 11 and 12, with pair i multiplied modulo X² − γᵢ. -/
def multiplyNTTs (a b : Poly) :=
  assemble fun i => baseMul (gamma i) (coord a i) (coord b i)

theorem coord_ntt (a : Poly) {i : Nat} (hi : i < 128) :
    coord (ntt a) i = (component a i 0, component a i 1) := by
  exact Prod.ext (ntt_component a hi (by decide : 0 < 2)) (ntt_component a hi (by decide : 1 < 2))

private theorem eval_zero (g : F) (n : Nat) : eval g (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eval, ih]; grind

private theorem component_empty (a b : Poly) (i : Nat) {d : Nat} (hd : d < 2) :
    component (partialProduct a b 0) i d = 0 := by
  unfold component
  refine Eq.trans (eval_congr ?_) (eval_zero _ _)
  intro j hj
  rw [partialProduct, read_get _ (by omega), Vector.getElem_ofFn]
  rfl

private theorem component_next (a b : Poly) (i : Nat) {n d : Nat} (hn : n < 256)
    (hd : d < 2) :
    component (partialProduct a b (n+1)) i d =
    component (partialProduct a b n) i d + read a n * component (rotate b n) i d := by
  unfold component
  rw [← eval_linear]
  apply eval_congr
  intro j hj
  have hi : 2*j+d < 256 := by omega
  rw [partialProduct, partialProduct, read_get _ hi, read_get _ hi,
    Vector.getElem_ofFn, Vector.getElem_ofFn, sum, read_rotate b (Nat.le_of_lt hn) hi]

/-- Each induction step accounts for one even and one odd monomial of a. -/
theorem partial_components (a b : Poly) (i : Nat) {n : Nat} (hn : n ≤ 128) :
    (component (partialProduct a b (2*n)) i 0, component (partialProduct a b (2*n)) i 1) =
    baseMul (gamma i)
      (eval (gamma i) (fun j => read a (2*j+0)) n, eval (gamma i) (fun j => read a (2*j+1)) n)
      (component b i 0, component b i 1) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, component_empty _ _ _ (by decide), component_empty _ _ _ (by decide)]
    apply Prod.ext <;> simp only [eval, baseMul] <;> grind
  | succ n ih =>
    have h0 : 2*n < 256 := by omega
    have h1 : 2*n+1 < 256 := by omega
    have ih' := ih (by omega)
    simp only [baseMul, Prod.mk.injEq] at ih'
    rw [Nat.mul_succ]
    apply Prod.ext <;> simp only [baseMul, eval, Nat.add_zero]
    · rw [component_next _ _ _ h1 (by decide), component_next _ _ _ h0 (by decide),
        rotate, component_shift_even, component_rotate _ _ _ (by decide),
        component_rotate _ _ _ (by decide)]
      grind
    · rw [component_next _ _ _ h1 (by decide), component_next _ _ _ h0 (by decide),
        rotate, component_shift_odd, component_rotate _ _ _ (by decide),
        component_rotate _ _ _ (by decide)]
      grind

theorem ntt_schoolbook (a b : Poly) :
    ntt (schoolbook a b) = multiplyNTTs (ntt a) (ntt b) := by
  apply coord_ext
  intro i hi
  rw [coord_ntt _ hi, multiplyNTTs, assemble_coord _ hi, coord_ntt _ hi, coord_ntt _ hi]
  have hp := partial_components a b i (Nat.le_refl 128)
  rw [show 2 * 128 = 256 by decide] at hp
  simp only [component, schoolbook] at *
  exact hp

theorem product_correct (a b : Poly) :
    intt (multiplyNTTs (ntt a) (ntt b)) = schoolbook a b := by
  rw [← ntt_schoolbook, intt_ntt]

end MlKem
