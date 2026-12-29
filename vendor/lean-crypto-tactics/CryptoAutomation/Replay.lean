import CryptoAutomation.Symbolic

/-!
Store a finite prefix of every written register for repeated reads.
A fallback retains the full function, so caching cannot silently zero
a lane. Both the cache size and the program are arbitrary.
-/
namespace CryptoAutomation.Symbolic.Replay

variable {Lit Op α : Type}

structure Row (α : Type) where
  values : List α
  fallback : Nat → α

def Row.get (r : Row α) (j : Nat) : α :=
  match r.values[j]? with
  | some v => v
  | none => r.fallback j

def cache (width : Nat) (f : Nat → α) : Row α := ⟨(List.range width).map f, f⟩

theorem get_cache (width : Nat) (f : Nat → α) (j : Nat) : (cache width f).get j = f j := by
  simp only [Row.get, cache, List.getElem?_map]
  by_cases h : j < width
  · rw [List.getElem?_range h]; rfl
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

structure State (α : Type) where
  rows : Nat → Row α

def initial (s : File α) : State α := ⟨fun i => ⟨[], s i⟩⟩

def State.read (s : State α) : File α := fun i => (s.rows i).get

def write (width : Nat) (a : Algebra Lit Op α) (s : State α) (w : Write Lit Op) : State α :=
  let row := cache width (fun j => (w.lane j).eval a s.read)
  ⟨fun i => if i == w.dst then row else s.rows i⟩

def execute (width : Nat) (a : Algebra Lit Op α) (s : File α)
    (p : List (Write Lit Op)) : State α :=
  p.foldl (write width a) (initial s)

theorem read_write (width : Nat) (a : Algebra Lit Op α) (s : State α) (w : Write Lit Op) :
    (write width a s w).read = step a s.read w := by
  funext i j
  simp only [State.read, write, step]
  split
  · rw [get_cache]
  · rfl

theorem read_fold (width : Nat) (a : Algebra Lit Op α) (s : State α)
    (p : List (Write Lit Op)) :
    (p.foldl (write width a) s).read = run a s.read p := by
  induction p generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih, read_write]
    rfl

theorem read_execute (width : Nat) (a : Algebra Lit Op α) (s : File α)
    (p : List (Write Lit Op)) :
    (execute width a s p).read = run a s p := by
  rw [execute, read_fold]
  rfl

end CryptoAutomation.Symbolic.Replay

/-!
For short programs no naming scheme is required. Keep the whole expression
and compare just the requested outputs to a formula over the initial file.
-/
namespace CryptoAutomation.Symbolic.Formula

variable {Lit Op α : Type}

abbrev Tree (Lit Op : Type) := Term (Nat × Nat) Lit Op

def raw : Algebra Lit Op (Tree Lit Op) := ⟨.lit, .bin⟩
def inputs : File (Tree Lit Op) := fun i j => .ref (i,j)

def simulate (width : Nat) (p : List (Write Lit Op)) :=
  Replay.execute width raw inputs p

def value (a : Algebra Lit Op α) (s : File α) (t : Tree Lit Op) :=
  t.eval a (fun (i,j) => s i j)

theorem read (a : Algebra Lit Op α) (s : File α) (width : Nat)
    (p : List (Write Lit Op)) (i j : Nat) :
    value a s ((simulate width p).read i j) = run a s p i j := by
  have hom : Hom raw a (value a s) := ⟨fun _ => rfl, fun _ _ _ => rfl⟩
  rw [simulate, Replay.read_execute]
  change mapFile (value a s) (run raw inputs p) i j = _
  rw [hom.run_eq]
  rfl

variable [BEq Lit] [LawfulBEq Lit] [BEq Op] [LawfulBEq Op]

theorem output {a : Algebra Lit Op α} {swap : Op → Bool} (comm : Commutes a swap)
    (s : File α) {width : Nat} {p : List (Write Lit Op)} {i j : Nat} {t : Tree Lit Op}
    (h : ((simulate width p).read i j).matchesWith swap t = true) :
    run a s p i j = value a s t := by
  rw [← read a s width]
  exact Term.matchesWith_sound comm _ _ _ h

end CryptoAutomation.Symbolic.Formula
