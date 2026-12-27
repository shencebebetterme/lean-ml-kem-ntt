import MlKem.Layout

/-! Refinement of the nested block / zip loop by a simultaneous layer.
The key invariant describes both the written prefix and the untouched suffix. -/

namespace MlKem.Stage
variable (s : Stage) {α : Type} [Inhabited α]

def slot (b j : Nat) := s.len * b + j

theorem slot_lt {b j : Nat} (hb : b < s.blocks) (hj : j < s.len) : s.slot b j < 128 := by
  have h := Nat.mul_le_mul_left s.len hb
  rw [Nat.mul_succ, s.pairs] at h
  unfold slot
  omega

theorem slot_parts {n : Nat} (hn : n < 128) :
    n / s.len < s.blocks ∧ n % s.len < s.len ∧ s.slot (n / s.len) (n % s.len) = n := by
  refine ⟨?_, Nat.mod_lt n s.pos, Nat.div_add_mod _ _⟩
  rwa [Nat.div_lt_iff_lt_mul s.pos, Nat.mul_comm, s.pairs]

theorem slot_inj {b c j k : Nat} (hj : j < s.len) (hk : k < s.len)
    (h : s.slot b j = s.slot c k) : b = c ∧ j = k := by
  have e := congrArg (· / s.len) h
  simp only [slot, Nat.mul_add_div s.pos, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hk,
    Nat.add_zero] at e
  subst c
  exact ⟨rfl, Nat.add_left_cancel h⟩

def owner (i : Nat) := s.slot (s.block i) (s.offset i)

theorem owner_lo (b : Nat) {j : Nat} (hj : j < s.len) :
    s.owner (s.lo b j) = s.slot b j := by
  obtain ⟨hb, ho, _⟩ := s.lo_layout b hj
  rw [owner, hb, ho]

theorem owner_hi (b : Nat) {j : Nat} (hj : j < s.len) :
    s.owner (s.hi b j) = s.slot b j := by
  obtain ⟨hb, ho, _⟩ := s.hi_layout b hj
  rw [owner, hb, ho]

def writePair (xs : Buffer α) (b j : Nat) (v : α × α) : Buffer α :=
  (xs.setIfInBounds (s.hi b j) v.2).setIfInBounds (s.lo b j) v.1

theorem pair_written (xs : Buffer α) (v : α × α) {b j : Nat}
    (hb : b < s.blocks) (hj : j < s.len) :
    s.pairAt (s.writePair xs b j v) b j = v := by
  obtain ⟨hne, hh⟩ := s.bounds hb hj
  have hl := Nat.lt_trans hne hh
  simp [pairAt, writePair, read_get _ hl, read_get _ hh, Nat.ne_of_lt hne]

theorem pair_untouched (xs : Buffer α) (v : α × α) {b c j k : Nat}
    (hj : j < s.len) (hc : c < s.blocks) (hk : k < s.len) (h : s.slot b j ≠ s.slot c k) :
    s.pairAt (s.writePair xs b j v) c k = s.pairAt xs c k := by
  have disjoint (x y : Nat) (hx : s.owner x = s.slot b j) (hy : s.owner y = s.slot c k) :
      x ≠ y := fun e => h (hx.symm.trans ((congrArg s.owner e).trans hy))
  have ll := disjoint _ _ (s.owner_lo b hj) (s.owner_lo c hk)
  have lh := disjoint _ _ (s.owner_lo b hj) (s.owner_hi c hk)
  have hl := disjoint _ _ (s.owner_hi b hj) (s.owner_lo c hk)
  have hh := disjoint _ _ (s.owner_hi b hj) (s.owner_hi c hk)
  obtain ⟨hne, hhi⟩ := s.bounds hc hk
  have hlo := Nat.lt_trans hne hhi
  simp [pairAt, writePair, read_get _ hlo, read_get _ hhi, ll, lh, hl, hh]

variable (op : Nat → α × α → α × α) (xs : Buffer α)

def loop : Nat → Buffer α
  | 0 => xs
  | n + 1 =>
    let a := loop n
    let b := n / s.len
    let j := n % s.len
    s.writePair a b j (op b (s.pairAt a b j))

theorem loop_inv {n : Nat} (hn : n ≤ 128) {b j : Nat}
    (hb : b < s.blocks) (hj : j < s.len) :
    s.pairAt (s.loop op xs n) b j =
      if s.slot b j < n then op b (s.pairAt xs b j) else s.pairAt xs b j := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    obtain ⟨hc, hk, hs⟩ := s.slot_parts (n := n) hn
    have prev := ih (by omega)
    rw [loop]
    by_cases eq : n = s.slot b j
    · obtain ⟨bc, jk⟩ := s.slot_inj hk hj (hs.trans eq)
      rw [bc, jk, s.pair_written _ _ hb hj, prev, ite_eq_right (by omega), ite_eq_left (by omega)]
    · have h : s.slot (n / s.len) (n % s.len) ≠ s.slot b j := fun he => eq (hs.symm.trans he)
      rw [s.pair_untouched _ _ hk hb hj h, prev]
      split <;> split <;> first | rfl | omega

theorem loop_eq_layer : s.loop op xs 128 = s.layer op xs := by
  apply s.ext
  intro b j hb hj
  rw [s.loop_inv _ _ (Nat.le_refl 128) hb hj, ite_eq_left (s.slot_lt hb hj),
    s.layer_pair _ _ hb hj]

end MlKem.Stage
