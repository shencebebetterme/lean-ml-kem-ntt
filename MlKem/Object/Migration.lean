import MlKem.Object.SsePack
import MlKem.Object.Client

/-!
Same client, two compiled encoders. The row-loop equivalence holds
on arbitrary memory. Specializing to the constructed key image then
reuses the scalar client's whole post-sampling specification.
-/
namespace MlKem.Object.SsePack
open PublicKey
open Encoder (Region suffix decodeTail movups)
variable {k : Nat}

def serialize (k : Nat) (m : Region) : Option (List Octet) := do
  let parts ← (List.finRange k).mapM fun i => execute (form k i.val) m (interval k i.val)
  let (src,dst) ← decodeTail (suffix k)
  if parts.flatten.length = dst then
    return parts.flatten ++ (movups m src ++ movups m (src+16))
  else none

/-- The two sets of linked packing intervals produce the same bytes,
including when the source words have nonzero bits above bit 11. -/
theorem serialize_eq (m : Region) (hk : 2 ≤ k) (h : k ≤ 4) :
    serialize k m = Encoder.serialize k m := by
  have e : (fun i : Fin k => execute (form k i.val) m (interval k i.val)) =
      fun i : Fin k => Encoder.execute k i.val m (Encoder.interval k i.val) :=
    funext fun i => execute_eq hk h i.isLt m
  rw [serialize, Encoder.serialize, e]

def publicBytes (c : Client.Context) (x : Inputs k) : Option (List Octet) := do
  let v ← Client.rows c x
  serialize k (Encoder.image (fun i : Fin k => v[i.val]) x.rho c.padding)

theorem agrees (c : Client.Context) (x : Inputs k) (hk : 2 ≤ k) (h : k ≤ 4) :
    publicBytes c x = Client.publicBytes c x := by
  simp only [publicBytes, Client.publicBytes, serialize_eq _ hk h]

theorem publicBytes_correct (c : Client.Context) (x : Inputs k) (v : Client.Valid c k)
    (hk : 2 ≤ k) (h : k ≤ 4) :
    (publicBytes c x).map (List.map BitVec.toNat) = some (spec x) := by
  rw [agrees c x hk h]
  exact Client.publicBytes_correct c x v hk h

end MlKem.Object.SsePack
