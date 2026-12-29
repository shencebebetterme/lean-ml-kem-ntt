import MlKem.Object.Migration

/-! Public encoding at the boundary between the transformed rows and the
serialized key. The two packing loops use different linked code intervals. -/
namespace MlKem.Object.PackingReplay
open Machine PublicKey
variable {k : Nat}

def expected (rows : Fin k → Poly) (rho : Vector Octet 32) : List Nat :=
  ((List.finRange k).flatMap fun i => encodeSpec (rows i)) ++ rho.toList.map BitVec.toNat

def observed (pack : Nat → Encoder.Region → Option (List Octet))
    (rows : Fin k → Poly) (rho : Vector Octet 32) (rest : Encoder.Region) : Option (List Nat) :=
  (pack k (Encoder.image (fun i => load (rows i)) rho rest)).map (List.map BitVec.toNat)

/-- Both packing loops agree with the arithmetic byte specification,
independently of every padding byte in the caller's image. -/
theorem both_encoders (rows : Fin k → Poly) (rho : Vector Octet 32) (rest : Encoder.Region)
    (lo : 2 ≤ k) (hi : k ≤ 4) :
    observed Encoder.serialize rows rho rest = some (expected rows rho) ∧
    observed SsePack.serialize rows rho rest = some (expected rows rho) := by
  simp only [observed, SsePack.serialize_eq _ lo hi, Encoder.serialize_eq _ _ _ lo hi,
    Option.map_some, List.map_append, List.map_flatMap, expected, encode_eq, and_self]

end MlKem.Object.PackingReplay
