import MlKem.Object.Decode
import MlKem.AVX2.Transform

/-!
Each name denotes a logical coefficient after a transform prefix. The
compiler can change register allocation, fuse shuffles, interleave stages
and commute operands. It has to produce the same named values. The rules
below describe only one coefficient of one mathematical step at a time.
-/
namespace MlKem.Object
open CryptoAutomation.Symbolic Machine

/-- The inverse uses a shift pair instead of the two multiplications by
512. This identity holds for the full signed word, including -32768. -/
theorem shift_scale (x : I16) :
    x.sshiftRight 7 - mulHi (x <<< 9) 3329 = mulConst x invScale := by
  have hi : mulHi x 512 = x.sshiftRight 7 := by
    apply BitVec.eq_of_toInt_eq
    rw [mulHi_exact, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      show (512 : I16).toInt = 512 by decide]
    omega
  rw [mulConst, fqmul, scale_checked.2.1, hi, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

/-- The compiler folds the Barrett subtraction into the signed constant. -/
theorem add_negative (x : I16) : x + quotient x * 62207 = barrett x := by
  rw [barrett, BitVec.sub_eq_add_neg, show (62207 : I16) = -3329 by decide, BitVec.mul_neg]

inductive Round where
  | stage (s : Stage)
  | reduce
  | scale
  deriving Repr

def next : Bool → Nat → Round
  | false, 0 => .stage .l128
  | false, 1 => .stage .l64
  | false, 2 => .stage .l32
  | false, 3 => .stage .l16
  | false, 4 => .stage .l8
  | false, 5 => .stage .l4
  | false, 6 => .stage .l2
  | false, _ => .reduce
  | true, 0 => .stage .l2
  | true, 1 => .stage .l4
  | true, 2 => .stage .l8
  | true, 3 => .reduce
  | true, 4 => .stage .l16
  | true, 5 => .stage .l32
  | true, 6 => .stage .l64
  | true, 7 => .stage .l128
  | true, _ => .scale

def finish (inverse : Bool) := if inverse then 9 else 8

def perform (inverse : Bool) (x : Lanes) : Round → Lanes
  | .stage s => s.layer (if inverse then AVX2.lazyOp s else forwardOp s) x
  | .reduce => x.map barrett
  | .scale => x.map (mulConst · invScale)

def target (inverse : Bool) (x : Lanes) : Nat → Lanes
  | 0 => x
  | n+1 => perform inverse (target inverse x n) (next inverse n)

inductive Key where
  | cell (round index : Nat)
  | scratch (slot lane : Nat)
  deriving Repr, DecidableEq

abbrev Tree := Term Key Nat Op

def denote (inverse : Bool) (x : Lanes) (other : File I16) : Key → I16
  | .cell n i => read (target inverse x n) i
  | .scratch i j => other i j

def butterfly (x : Tree) (z : I16) : Tree :=
  .bin .sub (.bin .high x (.lit z.toNat))
    (.bin .high (.bin .low x (.lit (z * qinv).toNat)) (.lit 3329))

def expandPair (inverse : Bool) (n i : Nat) (s : Stage) : Tree :=
  let b := s.block i
  let l : Tree := .ref (.cell n (s.lo b (s.offset i)))
  let h : Tree := .ref (.cell n (s.hi b (s.offset i)))
  if inverse then
    if i % s.span < s.len then .bin .add l h
    else butterfly (.bin .sub h l) (mont (factor (s.invIndex b)))
  else
    let t := butterfly h (mont (factor (s.fwdIndex b)))
    if i % s.span < s.len then .bin .add l t else .bin .sub l t

def expandRound (inverse : Bool) (n i : Nat) : Round → Tree
  | .stage s => expandPair inverse n i s
  | .reduce =>
    let x : Tree := .ref (.cell n i)
    let q := Term.bin .sar (.bin .add (.bin .high x (.lit 20159)) (.lit 512)) (.lit 10)
    .bin .add x (.bin .low q (.lit 62207))
  | .scale =>
    let x : Tree := .ref (.cell n i)
    .bin .sub (.bin .sar x (.lit 7)) (.bin .high (.bin .shl x (.lit 9)) (.lit 3329))

def expand (inverse : Bool) : Key → Tree
  | .cell (n+1) i =>
    if i < 256 then expandRound inverse n i (next inverse n) else .ref (.cell (n+1) i)
  | k => .ref k

/-- The first mentioned coefficient determines the candidate butterfly
pair. A wrong guess leaves the tree unchanged. -/
def first : Tree → Option (Nat × Nat)
  | .ref (.cell n i) => some (n,i)
  | .bin _ l r => (first l).or (first r)
  | _ => none

def guess (inverse : Bool) (t : Tree) : Option Key := do
  let .bin o _ _ := t | none
  guard (o == .add || o == .sub)
  let (n,i) ← first t
  let j := match next inverse n with
    | .stage s =>
      if o == .add then s.lo (s.block i) (s.offset i)
      else s.hi (s.block i) (s.offset i)
    | _ => i
  return .cell (n+1) j

def rules (inverse : Bool) : Rules Key Nat Op where
  swap
    | .add | .low | .high => true
    | _ => false
  guess := guess inverse
  expand := expand inverse

def names (inverse : Bool) : File Tree := fun i j =>
  let b := base inverse
  if b ≤ i ∧ i < b+16 ∧ j < 16 then .ref (.cell 0 ((i-b)*16+j))
  else .ref (.scratch i j)

def observe (inverse : Bool) (s : File Tree) (i : Nat) : Option Key :=
  (s (base inverse + i/16) (i%16)).name?

theorem butterfly_eval (env : Key → I16) (t : Tree) (z : I16) :
    (butterfly t z).eval words env = fqmul (t.eval words env) z := by
  simp only [butterfly, Term.eval, words, BitVec.ofNat_toNat]
  rfl

theorem expandPair_eval (inverse : Bool) (x : Lanes) (other : File I16)
    (n i : Nat) (hi : i < 256) (s : Stage) :
    (expandPair inverse n i s).eval words (denote inverse x other) =
      read (perform inverse (target inverse x n) (.stage s)) i := by
  cases inverse <;>
    simp only [expandPair, perform, Stage.layer, read_get _ hi, Vector.getElem_ofFn,
      Bool.false_eq_true, ite_false, ite_true, Stage.pairAt, AVX2.lazyOp, forwardOp] <;>
    split <;> simp only [butterfly_eval, Term.eval] <;> rfl

theorem expandRound_eval (inverse : Bool) (x : Lanes) (other : File I16)
    (n i : Nat) (hi : i < 256) (r : Round) :
    (expandRound inverse n i r).eval words (denote inverse x other) =
      read (perform inverse (target inverse x n) r) i := by
  cases r with
  | stage s => exact expandPair_eval _ _ _ _ _ hi s
  | reduce =>
    rw [perform, read_map _ _ hi]
    exact add_negative _
  | scale =>
    rw [perform, read_map _ _ hi]
    exact shift_scale _

theorem valid (inverse : Bool) (x : Lanes) (other : File I16) :
    (rules inverse).Valid words (denote inverse x other) where
  comm := by
    intro op ok a b
    cases op with
    | add => exact BitVec.add_comm a b
    | low => exact BitVec.mul_comm a b
    | high => exact congrArg hi16 (BitVec.mul_comm _ _)
    | sub | shl | sar => contradiction
  meaning := by
    intro k
    cases k with
    | scratch => rfl
    | cell n i =>
      cases n with
      | zero => rfl
      | succ n =>
        change (expand inverse (.cell (n+1) i)).eval words _ = _
        rw [expand]
        split
        next hi => exact expandRound_eval inverse x other n i hi _
        · rfl

end MlKem.Object
