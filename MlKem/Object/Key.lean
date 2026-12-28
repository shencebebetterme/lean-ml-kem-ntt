import MlKem.Object.Encoder
import MlKem.PublicKey

/-!
Interpret the offsets of the three compiled encoders. The caller places
the transformed rows and ρ in a struct. Unrelated bytes are arbitrary.
The output fold models copying each completed row into its final slot.
-/
namespace MlKem.Object.Encoder
open Machine PublicKey
variable {k : Nat}

theorem separated (hk : 2 ≤ k) (h : k ≤ 4) :
    tOffset k + 512*k ≤ rhoOffset k ∧ rhoOffset k + 32 < 2^31 := by
  have ks : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases ks with rfl | rfl | rfl <;> decide

def image (rows : Fin k → Lanes) (rho : Vector Octet 32) (rest : Region) : Region :=
  fun off =>
    let rel := off - tOffset k
    if h : tOffset k ≤ off ∧ rel/512 < k then
      let w := read (rows ⟨rel/512, h.2⟩) (rel%512/2)
      if rel%2 == 0 then Window.low w else Window.high w
    else if h : rhoOffset k ≤ off ∧ off-rhoOffset k < 32 then
      rho[off-rhoOffset k]
    else rest off

theorem image_byte (rows : Fin k → Lanes) (rho : Vector Octet 32) (rest : Region)
    (i : Fin k) {j : Nat} (hj : j < 512) :
    image rows rho rest (tOffset k + 512*i.val + j) =
      let w := read (rows i) (j/2)
      if j%2 == 0 then Window.low w else Window.high w := by
  simp only [image]
  rw [dite_eq_left (by omega)]
  have ei : (⟨(tOffset k + 512*i.val+j-tOffset k)/512, by omega⟩ : Fin k) = i :=
    Fin.ext (by simp only; omega)
  rw [ei, show (tOffset k + 512*i.val+j-tOffset k)%512 = j by omega,
    show (tOffset k + 512*i.val+j-tOffset k)%2 = j%2 by omega]

theorem reads (rows : Fin k → Lanes) (rho : Vector Octet 32) (rest : Region)
    (i : Fin k) : Reads (image rows rho rest) (tOffset k + 512*i.val) (rows i) := by
  intro j hj
  rw [word, Nat.add_assoc _ (2*j) 1, image_byte _ _ _ _ (by omega),
    image_byte _ _ _ _ (by omega)]
  simp only [show (2*j+1)%2 = 1 by omega, show (2*j)%2 = 0 by omega,
    show (2*j+1)/2 = j by omega, show (2*j)/2 = j by omega, BEq.rfl,
    ↓reduceIte, show (1 == (0 : Nat)) = false by decide, Bool.false_eq_true, Window.combine]

def movups (m : Region) (src : Nat) := (List.range' src 16).map m

theorem suffix_eq (rows : Fin k → Lanes) (rho : Vector Octet 32) (rest : Region)
    (hk : 2 ≤ k) (h : k ≤ 4) :
    movups (image rows rho rest) (rhoOffset k) ++
      movups (image rows rho rest) (rhoOffset k + 16) = rho.toList := by
  have sep := (separated hk h).1
  rw [movups, movups, ← List.map_append, show rhoOffset k + 16 = rhoOffset k + 1*16 by omega, List.range'_append]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have bound : i < 32 := by simpa using hi'
  rw [List.getElem_map, List.getElem_range', Nat.one_mul, Vector.getElem_toList]
  simp only [image]
  rw [dite_eq_right (by omega), dite_eq_left (by omega)]
  simp

def serialize (k : Nat) (m : Region) : Option (List Octet) := do
  let parts ← (List.finRange k).mapM fun i => execute k i.val m (interval k i.val)
  let (src,dst) ← decodeTail (suffix k)
  if parts.flatten.length = dst then
    return parts.flatten ++ (movups m src ++ movups m (src+16))
  else none

theorem serialize_eq (rows : Fin k → Lanes) (rho : Vector Octet 32) (rest : Region)
    (hk : 2 ≤ k) (h : k ≤ 4) :
    serialize k (image rows rho rest) =
      some (((List.finRange k).flatMap fun i => encode (rows i)) ++ rho.toList) := by
  have run : (fun i : Fin k => execute k i.val (image rows rho rest) (interval k i.val)) =
      fun i => (pure (encode (rows i)) : Option _) :=
    funext fun i => execute_eq hk h i.isLt (reads rows rho rest i)
  have len : ((List.finRange k).flatMap fun i => encode (rows i)).length = 384*k := by
    simp only [List.length_flatMap, encode_length, List.map_const', List.sum_replicate_nat,
      List.length_finRange, Nat.mul_comm k]
  rw [serialize, run, List.mapM_pure, decodedTail hk h]
  simp only [Bind.bind, Pure.pure, Option.bind_some, ← List.flatMap_def, len,
    ↓reduceIte, suffix_eq rows rho rest hk h]

/-- Materialize all rows before byte reads. Passing the formula as a
function would repeat the transforms on each byte of the struct. -/
def outputRows (x : Inputs k) : Vector Lanes k :=
  let sh := PublicKey.transform x.s
  let eh := PublicKey.transform x.e
  Vector.ofFn fun i => row x.matrix[i.val] sh eh[i.val]

def publicBytes (x : Inputs k) (rest : Region) :=
  let v := outputRows x
  serialize k (image (fun i : Fin k => v[i.val]) x.rho rest)

/-- Arithmetic from the object rows, followed by the linked packing
loops and suffix copy, agrees with the coefficient specification. -/
theorem publicBytes_correct (x : Inputs k) (rest : Region) (hk : 2 ≤ k) (h : k ≤ 4) :
    (publicBytes x rest).map (List.map BitVec.toNat) = some (spec x) := by
  simp only [publicBytes, serialize_eq _ _ _ hk h, Option.map_some, outputRows, Vector.getElem_ofFn]
  exact congrArg some (key_correct x h)

end MlKem.Object.Encoder
