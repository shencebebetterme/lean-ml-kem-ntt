import CryptoAutomation.Packing
import MlKem.Machine.Transform

/-!
ByteEncode₁₂ for a canonical polynomial. Mirror the two-word u128 group
in module-lattice's encoder, then refine it to three arithmetic digits.
The implementation here is handwritten, separate from the ELF intervals.
-/
namespace MlKem.PublicKey
open Machine

abbrev Octet := BitVec 8

def pack (x y : I16) : BitVec 128 :=
  BitVec.ofNat 128 x.toNat ||| (BitVec.ofNat 128 y.toNat <<< 12)

def bytes (x y : I16) : List Octet :=
  let w := pack x y
  [w.setWidth 8, (w >>> 8).setWidth 8, (w >>> 16).setWidth 8]

def digits (x y : F) : List Nat :=
  [x.val % 256, x.val / 256 + 16 * (y.val % 16), y.val / 16]

theorem pack_val (x y : F) :
    (pack (liftF x) (liftF y)).toNat = x.val + 4096 * y.val := by
  have h : (BitVec.ofNat 128 x.val).toNat = x.val := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [pack, liftF, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x.val < 2^16 by omega),
    Nat.mod_eq_of_lt (show y.val < 2^16 by omega)]
  rw [(CryptoAutomation.Packing.insert (w := 128) (i := 12) (d := 12)
    (a := BitVec.ofNat 128 x.val) (x := y.val) (by omega) (by omega) (by decide)).1, h]

theorem bytes_eq (x y : F) :
    (bytes (liftF x) (liftF y)).map BitVec.toNat = digits x y := by
  simp only [bytes, digits, List.map_cons, List.map_nil, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pack_val, List.cons.injEq]
  exact ⟨by omega, by omega, by omega, trivial⟩

/-- Decode a pair by the positions of the 4-bit fields in the middle byte. -/
def split (a b c : Nat) := (a + 256 * (b % 16), b / 16 + 16 * c)

theorem recover (x y : F) :
    (match (bytes (liftF x) (liftF y)).map BitVec.toNat with
     | [a,b,c] => some (split a b c)
     | _ => none) = some (x.val, y.val) := by
  rw [bytes_eq]
  simp only [digits, split, Option.some.injEq, Prod.mk.injEq]
  constructor <;> omega

def encode (x : Lanes) : List Octet :=
  (List.range 128).flatMap fun i => bytes (read x (2*i)) (read x (2*i+1))

def encodeSpec (x : Poly) : List Nat :=
  (List.range 128).flatMap fun i => digits (read x (2*i)) (read x (2*i+1))

theorem encode_eq (x : Poly) :
    (encode (load x)).map BitVec.toNat = encodeSpec x := by
  rw [encode, encodeSpec, List.map_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [load, read_map _ _ (by omega), read_map _ _ (by omega), bytes_eq]

theorem encode_length (x : Lanes) : (encode x).length = 384 := by
  simp only [encode, List.length_flatMap, bytes, List.length_cons, List.length_nil,
    List.map_const', List.sum_replicate_nat, List.length_range]

end MlKem.PublicKey
