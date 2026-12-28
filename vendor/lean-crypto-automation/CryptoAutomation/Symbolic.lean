import Std

/-!
A small checker for straight-line computations on lanes. The client can
guess a name for an intermediate expression. Each guess has to match an
expansion under the client's proved equations. Failed guesses leave the
expression intact. This keeps the heuristic outside the soundness proof.
-/

namespace CryptoAutomation.Symbolic

variable {Key Lit Op α β : Type}

inductive Term (Key Lit Op : Type) where
  | ref (name : Key)
  | lit (value : Lit)
  | bin (op : Op) (lhs rhs : Term Key Lit Op)
  deriving Repr, Inhabited

/-- A word domain with constants and binary operations. -/
structure Algebra (Lit Op α : Type) where
  literal : Lit → α
  apply : Op → α → α → α

abbrev Commutes (a : Algebra Lit Op α) (swap : Op → Bool) : Prop :=
  ∀ o, swap o = true → ∀ x y, a.apply o x y = a.apply o y x

namespace Term

def eval (a : Algebra Lit Op α) (env : Key → α) : Term Key Lit Op → α
  | ref k => env k
  | lit x => a.literal x
  | bin o l r => a.apply o (eval a env l) (eval a env r)

/-- Observe the name without constructing equality proofs for a whole tree. -/
def name? : Term Key Lit Op → Option Key
  | ref k => some k
  | _ => none

theorem name?_eq {t : Term Key Lit Op} {k : Key} :
    t.name? = some k ↔ t = .ref k := by
  cases t <;> simp [name?]

variable [BEq Key] [BEq Lit] [BEq Op]

/-- Match binary expressions up to operand swaps at permitted nodes.
For best performance, give intermediate expressions short names. -/
def matchesWith (swap : Op → Bool) : Term Key Lit Op → Term Key Lit Op → Bool
  | ref k, ref k' => k == k'
  | lit v, lit v' => v == v'
  | bin o l r, bin o' l' r' =>
    o == o' && ((matchesWith swap l l' && matchesWith swap r r') ||
      (swap o && matchesWith swap l r' && matchesWith swap r l'))
  | _, _ => false

variable [LawfulBEq Key] [LawfulBEq Lit] [LawfulBEq Op]

theorem matchesWith_sound {a : Algebra Lit Op α} {swap : Op → Bool}
    (comm : Commutes a swap) (env : Key → α) (x y : Term Key Lit Op)
    (h : x.matchesWith swap y = true) : x.eval a env = y.eval a env := by
  induction x generalizing y with
  | ref k | lit k =>
    cases y <;> simp [matchesWith] at h
    subst_vars
    rfl
  | bin o l r ihl ihr =>
    cases y with
    | ref | lit => simp [matchesWith] at h
    | bin o' l' r' =>
      simp only [matchesWith, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, ⟨hl, hr⟩ | ⟨⟨hs, hl⟩, hr⟩⟩
      · rw [eval, eval, ihl _ hl, ihr _ hr]
      · rw [eval, eval, ihl _ hl, ihr _ hr, comm _ hs]

end Term

/-- Only the meaning of `expand` and the flags in `swap` need proofs.
The candidate function can be incomplete or compute the wrong index. -/
structure Rules (Key Lit Op : Type) where
  swap : Op → Bool
  guess : Term Key Lit Op → Option Key
  expand : Key → Term Key Lit Op

namespace Rules

structure Valid (r : Rules Key Lit Op) (a : Algebra Lit Op α) (env : Key → α) : Prop where
  comm : Commutes a r.swap
  meaning : ∀ k, (r.expand k).eval a env = env k

variable [BEq Key] [BEq Lit] [BEq Op]

def contract (r : Rules Key Lit Op) (t : Term Key Lit Op) : Term Key Lit Op :=
  match r.guess t with
  | none => t
  | some k => if t.matchesWith r.swap (r.expand k) then .ref k else t

def algebra (r : Rules Key Lit Op) : Algebra Lit Op (Term Key Lit Op) where
  literal := .lit
  apply o x y := r.contract (.bin o x y)

variable [LawfulBEq Key] [LawfulBEq Lit] [LawfulBEq Op]

theorem contract_sound {r : Rules Key Lit Op} {a : Algebra Lit Op α} {env : Key → α}
    (valid : r.Valid a env) (t : Term Key Lit Op) :
    (r.contract t).eval a env = t.eval a env := by
  unfold contract
  split
  · rfl
  · split
    next h => exact ((Term.matchesWith_sound valid.comm env _ _ h).trans (valid.meaning _)).symm
    · rfl

end Rules

/-- A register file indexed first by storage slot, then by lane. The client
assigns separate slots to registers and memory. -/
abbrev File (α : Type) := Nat → Nat → α

inductive Arg (Lit : Type) where
  | atLane (slot lane : Nat)
  | imm (value : Lit)
  deriving Repr

inductive Expr (Lit Op : Type) where
  | copy (src : Arg Lit)
  | binary (op : Op) (lhs rhs : Arg Lit)
  deriving Repr

structure Write (Lit Op : Type) where
  dst : Nat
  lane : Nat → Expr Lit Op

def Arg.read (a : Algebra Lit Op α) (s : File α) : Arg Lit → α
  | .atLane i j => s i j
  | .imm v => a.literal v

def Expr.eval (a : Algebra Lit Op α) (s : File α) : Expr Lit Op → α
  | .copy x => x.read a s
  | .binary o x y => a.apply o (x.read a s) (y.read a s)

/-- Read both operands in the old file, including aliased destinations. -/
def step (a : Algebra Lit Op α) (s : File α) (w : Write Lit Op) : File α :=
  fun i j => if i == w.dst then (w.lane j).eval a s else s i j

def run (a : Algebra Lit Op α) (s : File α) (program : List (Write Lit Op)) : File α :=
  program.foldl (step a) s

def mapFile (f : α → β) (s : File α) : File β := fun i j => f (s i j)

structure Hom (a : Algebra Lit Op α) (b : Algebra Lit Op β) (f : α → β) : Prop where
  literal : ∀ v, f (a.literal v) = b.literal v
  apply : ∀ o x y, f (a.apply o x y) = b.apply o (f x) (f y)

namespace Hom

variable {a : Algebra Lit Op α} {b : Algebra Lit Op β} {f : α → β}

theorem arg (hom : Hom a b f) (s : File α) (x : Arg Lit) :
    f (x.read a s) = x.read b (mapFile f s) := by
  cases x with
  | atLane => rfl
  | imm => exact hom.literal _

theorem step_eq (hom : Hom a b f) (s : File α) (w : Write Lit Op) :
    mapFile f (step a s w) = step b (mapFile f s) w := by
  funext i j
  change f (if i == w.dst then _ else _) = if i == w.dst then _ else _
  split
  · cases w.lane j <;> simp only [Expr.eval, hom.apply, hom.arg]
  · rfl

theorem run_eq (hom : Hom a b f) (s : File α) (program : List (Write Lit Op)) :
    mapFile f (run a s program) = run b (mapFile f s) program := by
  induction program generalizing s with
  | nil => rfl
  | cons w ws ih =>
    change mapFile f (run a (step a s w) ws) = run b (step b (mapFile f s) w) ws
    rw [ih, hom.step_eq]

end Hom

variable [BEq Key] [BEq Lit] [BEq Op] [LawfulBEq Key] [LawfulBEq Lit] [LawfulBEq Op]
variable {r : Rules Key Lit Op} {a : Algebra Lit Op α} {env : Key → α}

theorem Rules.Valid.hom (valid : r.Valid a env) :
    Hom r.algebra a (Term.eval a env) :=
  ⟨fun _ => rfl, fun o x y => Rules.contract_sound valid (.bin o x y)⟩

/-- One symbolic run certifies any concrete file with the given meaning.
Only the requested output slots need to match. -/
theorem output_eq (valid : r.Valid a env) (s : File (Term Key Lit Op))
    (program : List (Write Lit Op)) (i j : Nat) (k : Key)
    (h : run r.algebra s program i j = .ref k) :
    run a (mapFile (Term.eval a env) s) program i j = env k := by
  rw [← valid.hom.run_eq, mapFile, h]
  rfl

end CryptoAutomation.Symbolic
