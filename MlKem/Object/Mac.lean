import MlKem.Object.Canonical
import MlKem.Object.MacCertificate

/-!
Replay the three decoded regions. The caller supplies the normalized
iterator as a list of pairs and the disjoint input/output regions as
separate vectors. All four streams in the update use one common index.
-/
namespace MlKem.Object.Mac
open Machine CryptoAutomation.Symbolic

abbrev PreparedBuffer := Vector Prepared 128

/-- Slots for a pair of u16 values and three 16-bit memory sources.
VPMOVSXWD applies sign extension after the load. -/
def operand (a : Lanes) (b : PreparedBuffer) (page i : Nat) : I32 :=
  if h : i < 128 then
    match page with
    | 0 => pack (read a (2*i)) (read a (2*i+1))
    | 1 => b[i].b0.setWidth 32
    | 2 => b[i].b1.setWidth 32
    | 3 => b[i].b1Gamma.setWidth 32
    | _ => 0
  else 0

def feed (s : File I32) (a : Lanes) (b : PreparedBuffer) : File I32 := fun r j =>
  if r < 64 then s r j else operand a b ((r-64)/16) ((r%16)*8+j)

def atPair (s : File I32) (slot i : Nat) := s (slot+i/8) (i%8)

theorem fed (s : File I32) (a : Lanes) (b : PreparedBuffer) (slot i : Nat)
    (hs : 64 ≤ slot) (aligned : slot%16 = 0) (hi : i < 128) :
    atPair (feed s a b) slot i = operand a b ((slot-64)/16) i := by
  rw [atPair, feed, ite_eq_right (by omega),
    show (slot+i/8-64)/16 = (slot-64)/16 by omega,
    show ((slot+i/8)%16)*8+i%8 = i by omega]

/-- Preserve the instruction order before reassociating the dword sums. -/
def next (s : File I32) (i : Nat) : I32 × I32 :=
  let a := pack (lo (atPair s 64 i)) (hi (s 0 (i%8)))
  let b := atPair s 64 i >>> 16
  let x := fun r => (lo (atPair s r i)).signExtend 32
  (atPair s 16 i + a * x 80 + b * x 112, atPair s 32 i + b * x 80 + a * x 96)

theorem next_eq (s : File I32) (a : Lanes) (b : PreparedBuffer) {i : Nat}
    (h : i < 128) (hz : s 0 (i%8) = 0) :
    next (feed s a b) i = Source.Product.step (acc s i).1 (acc s i).2
      (read a (2*i)) (read a (2*i+1)) b[i].b0 b[i].b1 b[i].b1Gamma := by
  have prev (slot : Nat) (hs : slot < 48) :
      atPair (feed s a b) slot i = atPair s slot i := by
    rw [atPair, feed, ite_eq_left (by omega)]
    rfl
  have zero : feed s a b 0 (i%8) = 0 := hz
  simp only [next, zero, fed s a b 64 i (by decide) (by decide) h,
    fed s a b 80 i (by decide) (by decide) h, fed s a b 96 i (by decide) (by decide) h,
    fed s a b 112 i (by decide) (by decide) h, prev 16 (by decide), prev 32 (by decide)]
  simp only [show (64-64)/16 = 0 from rfl, show (80-64)/16 = 1 from rfl,
    show (96-64)/16 = 2 from rfl, show (112-64)/16 = 3 from rfl,
    operand, dite_eq_left h, low_pack, shift_pack, show hi 0 = 0 by decide, zero_high]
  have narrow (x : I16) : lo (x.setWidth 32) = x := by
    rw [lo, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  rw [narrow, narrow, narrow, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_comm ((read a (2*i+1)).setWidth 32 * b[i].b0.signExtend 32)]
  rfl

def start (scratch : File I32) := Replay.execute 8 algebra scratch program.init

def step (s : Replay.State I32) (p : Lanes × Lanes) :=
  let b := Prepare.execute p.2 (fun _ _ => 0)
  Replay.execute 8 algebra (feed s.read p.1 b) program.step

def finish (s : Replay.State I32) : Lanes :=
  let result := Replay.execute 8 algebra s.read program.finish
  assemble fun i =>
    let y := result.read (48+i/8) (i%8)
    (lo y, hi y)

def execute (ps : List (Lanes × Lanes)) (scratch : File I32) : Lanes :=
  let s := ps.foldl step (start scratch)
  Canonical.execute (finish s) (fun _ _ => 0)

def Inv (s : Replay.State I32) (i : Nat) (v : I32 × I32) :=
  s.read 0 (i%8) = 0 ∧ acc s.read i = v

theorem start_inv (scratch : File I32) {i : Nat} (hi : i < 128) :
    Inv (start scratch) i (0,0) := by
  rw [Inv, start, Replay.read_execute]
  exact rows_eq (zero := fun _ => .lit 0) (expected := fun _ => (.lit 0, .lit 0))
    initialized scratch hi

theorem step_inv (s : Replay.State I32) (p : Lanes × Lanes) {i : Nat} (hi : i < 128)
    {v : I32 × I32} (inv : Inv s i v) :
    Inv (step s p) i (Source.accumStep i v p) := by
  let b := Prepare.execute p.2 (fun _ _ => 0)
  let file := feed s.read p.1 b
  have h := rows_eq (zero := zeroReg) (expected := update) updated file hi
  rw [Inv, step, Replay.read_execute]
  refine ⟨h.1.trans inv.1, h.2.trans ?_⟩
  change next (feed s.read p.1 b) i = _
  rw [next_eq _ _ _ hi inv.1, inv.2]
  have prepared : b[i] = prepare (baseFactor i) (coord p.2 i) := Prepare.correct _ _ _ hi
  rw [prepared]
  rfl

theorem fold_inv (s : Replay.State I32) (ps : List (Lanes × Lanes)) {i : Nat}
    (hi : i < 128) {v : I32 × I32} (inv : Inv s i v) :
    Inv (ps.foldl step s) i (ps.foldl (Source.accumStep i) v) := by
  induction ps generalizing s v with
  | nil => exact inv
  | cons p ps ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (step s p) (v := Source.accumStep i v p) (step_inv s p hi inv)

/-- A bit-for-bit statement on arbitrary word inputs. The separate field
refinement uses canonical inputs and at most four terms. -/
theorem correct (ps : List (Lanes × Lanes)) (scratch : File I32) :
    execute ps scratch = Source.accumulate ps := by
  rw [execute, Canonical.correct]
  apply coord_ext
  intro i hi
  have inv := fold_inv _ ps hi (start_inv scratch hi)
  rw [coord_map _ _ hi, finish, assemble_coord _ hi, Replay.read_execute, output _ _ hi,
    reduced_pair, inv.2, Source.accumulate, assemble_coord _ hi, Source.canonical_eq]

end MlKem.Object.Mac
