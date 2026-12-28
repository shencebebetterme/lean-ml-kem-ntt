import MlKem.Encode12
import MlKem.Object.Addition
import MlKem.Object.Window

/-!
Public output of K-PKE.KeyGen after sampling. Â is already in the
transform domain. The reference interprets each of its entries via
mathematical INTT, uses signed schoolbook products and evaluates directly.
No seed expander or sampling assumption is required by the theorems.
-/
namespace MlKem.PublicKey
open Machine Object.Window
variable {k : Nat}

structure Inputs (k : Nat) where
  matrix : Vector (Vector Poly k) k
  s : Vector Poly k
  e : Vector Poly k
  rho : Vector Octet 32

def transform (v : Vector Poly k) := v.map (Object.forward ∘ load)

def operands (a : Vector Poly k) (sh : Vector Lanes k) :=
  (List.finRange k).map fun j => (load a[j.val], sh[j.val])

def products (a s : Vector Poly k) :=
  (List.finRange k).map fun j => (intt a[j.val], s[j.val])

theorem operands_eq (a s : Vector Poly k) :
    operands a (transform s) = ((products a s).map nttPair).map loadPair := by
  simp only [operands, products, List.map_map, transform]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, Vector.getElem_map, loadPair, nttPair,
    ntt_intt, Object.forward_direct, ← ntt_eq_direct]

def finish (v eh : Lanes) :=
  Object.Addition.execute v eh (fun _ _ => 0) (fun _ _ => 0)

def row (a : Vector Poly k) (sh : Vector Lanes k) (eh : Lanes) :=
  finish (Object.accumulate (operands a sh)) eh

def reference (a s : Vector Poly k) (e : Poly) : Poly :=
  direct (addPoly (dotSpec (products a s)) e)

theorem row_correct (a s : Vector Poly k) (e : Poly) (hk : k ≤ 4) :
    row a (transform s) (Object.forward (load e)) = load (reference a s e) := by
  rw [row, operands_eq, Object.accumulate_eq,
    Source.accumulate_correct _ (by simpa only [List.length_map, products, List.length_finRange]),
    ← ntt_dot, Object.forward_direct, ← ntt_eq_direct, finish,
    Object.Addition.correct, ← ntt_add, ntt_eq_direct]
  rfl

/-- Run the same row through the byte-addressed paired iterator instead.
The layout, starting index, unused memory and initial registers can vary. -/
def rowAt (b : Bases) (first : Nat) (u : Surroundings) (a : Vector Poly k)
    (sh : Vector Lanes k) (eh : Lanes) :=
  (Object.Window.accumulate b first (operands a sh) u).map (finish · eh)

theorem rowAt_correct (b : Bases) (first : Nat) (u : Surroundings)
    (a s : Vector Poly k) (e : Poly) (valid : Valid b first k) (hk : k ≤ 4) :
    rowAt b first u a (transform s) (Object.forward (load e)) =
      some (load (reference a s e)) := by
  rw [rowAt, Object.Window.accumulate_eq _ _ _ _
    (by simpa only [operands, List.length_map, List.length_finRange] using valid),
    ← row_correct a s e hk]
  rfl

/-- Transform each vector once. Encode rows in order, then append ρ. -/
def key (x : Inputs k) : List Octet :=
  let sh := transform x.s
  let eh := transform x.e
  ((List.finRange k).flatMap fun i =>
    encode (row x.matrix[i.val] sh eh[i.val])) ++ x.rho.toList

def spec (x : Inputs k) : List Nat :=
  ((List.finRange k).flatMap fun i =>
    encodeSpec (reference x.matrix[i.val] x.s x.e[i.val])) ++ x.rho.toList.map BitVec.toNat

theorem key_correct (x : Inputs k) (hk : k ≤ 4) :
    (key x).map BitVec.toNat = spec x := by
  simp only [key, spec, List.map_append, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg (· ++ x.rho.toList.map BitVec.toNat)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i _
  change (encode (row _ _ ((x.e.map (Object.forward ∘ load))[i.val]))).map _ = _
  rw [Vector.getElem_map, Function.comp_apply, row_correct _ _ _ hk, encode_eq]

theorem key_length (x : Inputs k) : (key x).length = 384 * k + 32 := by
  simp only [key, List.length_append, List.length_flatMap, encode_length, List.map_const',
    List.sum_replicate_nat, List.length_finRange, Vector.length_toList, Nat.mul_comm k]

end MlKem.PublicKey
