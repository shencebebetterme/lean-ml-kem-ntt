import MlKem.Object.Cursor
import MlKem.Object.Refinement

/-!
Run the outer iterator from its header, with all operand reads coming
from byte addresses. Prove it implements the normalized list semantics
for any valid slice. A zero fuel result makes a missed exit observable.
-/
namespace MlKem.Object.Window
open Machine CryptoAutomation.Symbolic

abbrev State := Replay.State I32

def update (m : Memory) (c : Cursor) (s : State) : State :=
  Replay.execute 8 Mac.algebra (feed m c s.read) Mac.program.step

/-- The increment at 0x150 changes the index, not the two data pointers.
The update uses their old values. The latch at 0x1e6 compares the new index. -/
def loop (q : Params) (m : Memory) (stop : Address) : Nat → Cursor → State → Option State
  | 0, _, _ => none
  | fuel+1, c, s =>
    let s' := update m c s
    let c' := advance q c
    if c'.rax = stop then some s' else loop q m stop fuel c' s'

def outer (q : Params) (h : Header) (m : Memory) (s : State) :=
  let first := h q.beginAt
  let stop := h q.endAt
  if first < stop then loop q m stop (stop.toNat-first.toNat) (enter q h) s
  else some s

def run (h : Header) (m : Memory) (scratch : File I32) : Option Lanes := do
  let q ← params Image.accumulate
  let s ← outer q h m (Mac.start scratch)
  return Canonical.execute (Mac.finish s) (fun _ _ => 0)

def Reads (b : Bases) (m : Memory) (first : Nat) (ps : List Pair) : Prop :=
  ∀ k p, ps[k]? = some p → ∀ s, update m (cursor b (first+k)) s = Mac.step s p

theorem reads {b : Bases} {first : Nat} {ps : List Pair} (v : Valid b first ps.length)
    (rest : Memory) : Reads b (image b first (ps.map block) rest) first ps := by
  intro k p hp s
  have hs : (ps.map block)[k]? = some (block p) := by rw [List.getElem?_map, hp]; rfl
  have hv : Valid b first (ps.map block).length := by rw [List.length_map]; exact v
  rw [update, feed_eq rest hv hs]
  rfl

theorem loop_eq {b : Bases} {m : Memory} {first : Nat} {ps : List Pair}
    (v : Reads b m first ps) (limit : first + ps.length < 2^64) (h : ps ≠ []) (s : State) :
    loop pinned m (addr (first+ps.length)) ps.length (cursor b first) s =
      some (ps.foldl Mac.step s) := by
  induction ps generalizing first s with
  | nil => contradiction
  | cons p ps ih =>
    have head := v 0 p rfl s
    rw [Nat.add_zero] at head
    rw [List.length_cons, loop, advance_eq, head, List.foldl_cons]
    cases ps with
    | nil => simp only [List.length_nil, cursor, List.foldl_nil, ite_true]
    | cons r rs =>
      let n := (r :: rs).length
      have hn : n > 0 := by simp [n]
      have bound : first + (n+1) < 2^64 := limit
      have diff : (cursor b (first+1)).rax ≠ addr (first+(n+1)) := by
        change addr (first+1) ≠ _
        rw [Ne, BitVec.toNat_eq, addr_value (by omega), addr_value bound]
        omega
      have step : Reads b m (first+1) (r::rs) := by
        intro k a ha t
        have next := v (k+1) a (List.getElem?_cons_succ.trans ha) t
        rw [show first+(k+1) = first+1+k by omega] at next
        exact next
      rw [ite_eq_right diff, show first+((r::rs).length+1) = first+1+(r::rs).length by omega]
      apply ih step _ (by simp)
      exact show first+1+n < 2^64 by omega

theorem outer_eq {b : Bases} {m : Memory} {first : Nat} {ps : List Pair}
    (v : Reads b m first ps) (limit : first+ps.length < 2^64) (extra : Header) (s : State) :
    outer pinned (header b first ps.length extra) m s = some (ps.foldl Mac.step s) := by
  rw [outer, enter_eq]
  change (if addr first < addr (first+ps.length) then
    loop pinned m (addr (first+ps.length))
      ((addr (first+ps.length)).toNat - (addr first).toNat) (cursor b first) s
    else some s) = _
  simp only [BitVec.lt_def, addr_value (by omega : first < 2^64), addr_value limit,
    Nat.add_sub_cancel_left]
  by_cases h : ps = []
  · subst ps
    simp
  · rw [ite_eq_left (by cases ps <;> simp_all)]
    exact loop_eq v limit h s

/-- Bytes outside the two input slices, unused header fields and old
scratch words are arbitrary and independent. -/
structure Surroundings where
  rest : Memory
  extra : Header
  scratch : File I32

def accumulate (b : Bases) (first : Nat) (ps : List Pair) (u : Surroundings) :=
  run (header b first ps.length u.extra) (image b first (ps.map block) u.rest) u.scratch

theorem accumulate_eq (b : Bases) (first : Nat) (ps : List Pair) (u : Surroundings)
    (v : Valid b first ps.length) :
    accumulate b first ps u = some (Object.accumulate ps) := by
  rw [accumulate, run, params_eq]
  dsimp only [Option.bind_some, Bind.bind]
  rw [outer_eq (reads v u.rest) v.limit]
  change some (Mac.execute ps u.scratch) = _
  rw [Mac.correct, Object.accumulate_eq]

def dot (b : Bases) (first : Nat) (ps : List Pair) (u : Surroundings) :=
  (accumulate b first (ps.map (Prod.map Object.forward Object.forward)) u).map Object.inverse

theorem dot_correct (b : Bases) (first : Nat) (ps : List (Poly × Poly)) (u : Surroundings)
    (v : Valid b first ps.length) (hk : ps.length ≤ 4) :
    dot b first (ps.map loadPair) u = some (load (dotSpec ps)) := by
  rw [dot, accumulate_eq _ _ _ _ (by simpa only [List.length_map] using v)]
  exact congrArg some (Object.dot_correct ps hk)

end MlKem.Object.Window
