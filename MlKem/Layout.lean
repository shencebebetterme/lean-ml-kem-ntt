import Std

/-!
Addressing of the 256-slot in-place schedule. A block of size 2·len splits
into two disjoint halves. The stage semantics below is simultaneous. An
independent write-loop refinement in InPlace justifies that choice.
-/

namespace MlKem

abbrev Buffer (α : Type) := Vector α 256
abbrev F := Fin 3329
abbrev Poly := Buffer F

variable {α β : Type}

def read [Inhabited α] (xs : Buffer α) (i : Nat) : α :=
  if h : i < 256 then xs[i] else default

theorem read_get [Inhabited α] (xs : Buffer α) {i : Nat} (h : i < 256) :
    read xs i = xs[i] := dite_eq_left h

theorem read_ofFn [Inhabited α] (f : Nat → α) {i : Nat} (h : i < 256) :
    read (Vector.ofFn (fun j => f j.val)) i = f i := by
  rw [read_get _ h, Vector.getElem_ofFn]

theorem read_map [Inhabited α] [Inhabited β] (xs : Buffer α) (f : α → β) {i : Nat}
    (h : i < 256) : read (xs.map f) i = f (read xs i) := by
  rw [read_get _ h, Vector.getElem_map, read_get _ h]

theorem buffer_ext [Inhabited α] {x y : Buffer α}
    (h : ∀ i, i < 256 → read x i = read y i) : x = y := by
  apply Vector.ext
  intro i hi
  simpa only [read_get _ hi] using h i hi

/-- In forward execution order, named by the distance between paired lanes. -/
inductive Stage where
  | l128 | l64 | l32 | l16 | l8 | l4 | l2
  deriving DecidableEq, Repr

namespace Stage

def len : Stage → Nat
  | l128 => 128 | l64 => 64 | l32 => 32 | l16 => 16
  | l8 => 8 | l4 => 4 | l2 => 2

def blocks (s : Stage) := 128 / s.len
def span (s : Stage) := s.len + s.len
def half (s : Stage) := s.len / 2

theorem pos (s : Stage) : 0 < s.len := by cases s <;> decide
theorem span_pos (s : Stage) : 0 < s.span := by cases s <;> decide
theorem half_pos (s : Stage) : 0 < s.half := by cases s <;> decide
theorem len_eq (s : Stage) : s.len = s.half + s.half := by cases s <;> decide
theorem full (s : Stage) : s.span * s.blocks = 256 := by cases s <;> decide
theorem pairs (s : Stage) : s.len * s.blocks = 128 := by cases s <;> decide

variable (s : Stage)

def lo (b j : Nat) := s.span * b + j
def hi (b j : Nat) := s.span * b + s.len + j

theorem bounds {b j : Nat} (hb : b < s.blocks) (hj : j < s.len) :
    s.lo b j < s.hi b j ∧ s.hi b j < 256 := by
  have h := Nat.mul_le_mul_left s.span hb
  rw [Nat.mul_succ, full] at h
  unfold lo hi
  unfold span at *
  omega

/-- Every address has a block, an offset and a unique choice of half. -/
theorem cover {i : Nat} (hi : i < 256) :
    ∃ b j, b < s.blocks ∧ j < s.len ∧ (i = s.lo b j ∨ i = s.hi b j) := by
  have hb : i / s.span < s.blocks := by
    rw [Nat.div_lt_iff_lt_mul s.span_pos, Nat.mul_comm, s.full]
    exact hi
  have he := Nat.div_add_mod i s.span
  have hr := Nat.mod_lt i s.span_pos
  by_cases hl : i % s.span < s.len
  · exact ⟨_, _, hb, hl, .inl he.symm⟩
  · refine ⟨_, i % s.span - s.len, hb, ?_, .inr ?_⟩
    · unfold span at *
      omega
    · unfold Stage.hi
      omega

def block (i : Nat) := i / s.span
def offset (i : Nat) :=
  let r := i % s.span
  if r < s.len then r else r - s.len

theorem lo_layout (b : Nat) {j : Nat} (hj : j < s.len) :
    s.block (s.lo b j) = b ∧ s.offset (s.lo b j) = j ∧ s.lo b j % s.span < s.len := by
  have h : j < s.span := by unfold span; omega
  simp [lo, block, offset, Nat.mul_add_div s.span_pos, Nat.mod_eq_of_lt h,
    Nat.div_eq_of_lt h, hj]

theorem hi_layout (b : Nat) {j : Nat} (hj : j < s.len) :
    s.block (s.hi b j) = b ∧ s.offset (s.hi b j) = j ∧ ¬ s.hi b j % s.span < s.len := by
  have h : s.len + j < s.span := Nat.add_lt_add_left hj _
  simp [hi, Nat.add_assoc, block, offset, Nat.mul_add_div s.span_pos,
    Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  omega

def pairAt [Inhabited α] (xs : Buffer α) (b j : Nat) : α × α :=
  (read xs (s.lo b j), read xs (s.hi b j))

/-- An arbitrary block-indexed butterfly. Each output reads just one input pair. -/
def layer [Inhabited α] (op : Nat → α × α → α × α) (xs : Buffer α) : Buffer α :=
  Vector.ofFn fun i =>
    let b := s.block i
    let v := op b (s.pairAt xs b (s.offset i))
    if i.val % s.span < s.len then v.1 else v.2

theorem layer_pair [Inhabited α] (op : Nat → α × α → α × α) (xs : Buffer α)
    {b j : Nat} (hb : b < s.blocks) (hj : j < s.len) :
    s.pairAt (s.layer op xs) b j = op b (s.pairAt xs b j) := by
  obtain ⟨hlt, hhi⟩ := s.bounds hb hj
  have hlo := Nat.lt_trans hlt hhi
  obtain ⟨bl, ol, pl⟩ := s.lo_layout b hj
  obtain ⟨bh, oh, ph⟩ := s.hi_layout b hj
  unfold pairAt layer
  rw [read_get _ hlo, read_get _ hhi, Vector.getElem_ofFn, Vector.getElem_ofFn]
  simp only [bl, bh, ol, oh, pl, ph, ite_true, ite_false]
  rfl

theorem pair_map [Inhabited α] [Inhabited β] (f : α → β) (xs : Buffer α)
    {b j : Nat} (hb : b < s.blocks) (hj : j < s.len) :
    s.pairAt (xs.map f) b j = Prod.map f f (s.pairAt xs b j) := by
  obtain ⟨hlt, hhi⟩ := s.bounds hb hj
  unfold pairAt
  rw [read_map _ _ (Nat.lt_trans hlt hhi), read_map _ _ hhi]
  rfl

theorem ext [Inhabited α] {xs ys : Buffer α}
    (h : ∀ b j, b < s.blocks → j < s.len → s.pairAt xs b j = s.pairAt ys b j) :
    xs = ys := by
  apply buffer_ext
  intro i hi
  obtain ⟨b, j, hb, hj, he⟩ := s.cover hi
  rcases he with rfl | rfl
  · exact congrArg Prod.fst (h b j hb hj)
  · exact congrArg Prod.snd (h b j hb hj)

end Stage
end MlKem
