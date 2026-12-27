import Lean
import CryptoAutomation.Interval

/-!
Proof-producing interval arithmetic. The elaborator identifies operations and
selects lemmas. Only the kernel-checked lemma applications become proof terms.
This tactic deliberately leaves correlations and modular identities to the caller.
-/

namespace CryptoAutomation.Bounds
open Lean Meta Elab Tactic

private def same (a b : Expr) : MetaM Bool :=
  withReducible <| isDefEq a b

private def sides? (name : Name) (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOf name && e.getAppNumArgs ≥ 2 then
    some (e.appFn!.appArg!, e.appArg!)
  else none

/-- Prefer an invariant from the proof context over a type's full range. -/
private def localProof? (x : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t := decl.type.consumeMData
    if t.isAppOfArity ``Interval 3 then
      let v := t.getAppArgs[0]!
      if ← same x v then return some decl.toExpr
    if let some (left, right) := sides? ``And t then
      if let some (_, a) := sides? ``LE.le left then
        if let some (b, _) := sides? ``LE.le right then
          if (← same a x) && (← same b x) then
            return some (← mkAppM ``Interval.ofBounds #[decl.toExpr])
    for (rel, rule) in [(``LE.le, ``Interval.ofAbs), (``LT.lt, ``Interval.ofAbsLt)] do
      if let some (lhs, _) := sides? rel t then
        if lhs.isAppOf ``Int.natAbs then
          let a := lhs.appArg!
          if ← same a x then return some (← mkAppM rule #[decl.toExpr])
  return none

private def localNatProof? (x : Expr) : MetaM (Option Expr) := do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t := decl.type.consumeMData
    if let some (left, right) := sides? ``And t then
      if let some (_, a) := sides? ``LE.le left then
        for (rel, rule) in [(``LE.le, ``Interval.natBounds), (``LT.lt, ``Interval.natBoundsLt)] do
          if let some (b, _) := sides? rel right then
            if (← same a x) && (← same b x) then
              return some (← mkAppM rule #[decl.toExpr])
    for (rel, rule) in [(``LE.le, ``Interval.natLe), (``LT.lt, ``Interval.natLt)] do
      if let some (a, _) := sides? rel t then
        if ← same a x then return some (← mkAppM rule #[decl.toExpr])
  return none

private def positive (d : Expr) : MetaM Expr := do
  let zero := if (← inferType d).isConstOf ``Nat then mkNatLit 0 else mkIntLit 0
  let p ← mkAppM ``LT.lt #[zero, d]
  for decl in ← getLCtx do
    if !decl.isImplementationDetail && (← same p decl.type) then return decl.toExpr
  if !d.hasFVar && (← isDefEq (← mkDecide p) (mkConst ``true)) then
    return ← mkDecideProof p
  throwError "word_interval needs a positive divisor, got {d}"

private def binaryRules : List (Name × Name) :=
  [(``HAdd.hAdd, ``Interval.add), (``Add.add, ``Interval.add), (``Int.add, ``Interval.add),
   (``HSub.hSub, ``Interval.sub), (``Sub.sub, ``Interval.sub), (``Int.sub, ``Interval.sub),
   (``HMul.hMul, ``Interval.mul), (``Mul.mul, ``Interval.mul), (``Int.mul, ``Interval.mul)]

private def natRules : List (Name × Name) :=
  [(``HAdd.hAdd, ``Interval.natAdd), (``Add.add, ``Interval.natAdd), (``Nat.add, ``Interval.natAdd),
   (``HSub.hSub, ``Interval.natSub), (``Sub.sub, ``Interval.natSub), (``Nat.sub, ``Interval.natSub),
   (``HMul.hMul, ``Interval.natMul), (``Mul.mul, ``Interval.natMul), (``Nat.mul, ``Interval.natMul)]

-- Preserve the cast recognized by omega's rules for products and division.
private def toIntExpr (x : Expr) : Expr :=
  mkApp3 (mkConst ``Nat.cast [Level.zero]) (mkConst ``Int) (mkConst ``instNatCastInt) x

private partial def derive (input : Expr) : MetaM Expr := do
  let x := input.consumeMData.headBeta
  if !x.hasFVar then return ← mkAppM ``Interval.point #[x]
  if let some h ← localProof? x then return h
  if x.isAppOf ``BitVec.toInt then return ← mkAppM ``Interval.signed #[x.appArg!]
  if x.isAppOf ``Nat.cast || x.isAppOf ``Int.ofNat then
    let val := x.appArg!.consumeMData
    if let some h ← localNatProof? val then return h
    if val.isAppOf ``BitVec.toNat then return ← mkAppM ``Interval.unsigned #[val.appArg!]
    if val.isAppOf ``Fin.val then return ← mkAppM ``Interval.fin #[val.appArg!]
    for (op, rule) in natRules do
      if let some (a, b) := sides? op val then
        return ← mkAppM rule #[← derive (toIntExpr a), ← derive (toIntExpr b)]
    for op in [``HDiv.hDiv, ``Div.div, ``Nat.div] do
      if let some (a, b) := sides? op val then
        return ← mkAppM ``Interval.natDiv #[← derive (toIntExpr a), ← positive b]
    for op in [``HMod.hMod, ``Mod.mod, ``Nat.mod] do
      if let some (a, b) := sides? op val then
        return ← mkAppM ``Interval.natMod #[a, ← positive b]
  if x.isAppOf ``Neg.neg || x.isAppOf ``Int.neg then
    return ← mkAppM ``Interval.neg #[← derive x.appArg!]
  for (op, lemmaName) in binaryRules do
    if let some (a, b) := sides? op x then
      return ← mkAppM lemmaName #[← derive a, ← derive b]
  for op in [``HDiv.hDiv, ``Div.div, ``Int.ediv] do
    if let some (a, b) := sides? op x then
      return ← mkAppM ``Interval.ediv #[← derive a, ← positive b]
  for op in [``HMod.hMod, ``Mod.mod, ``Int.emod] do
    if let some (a, b) := sides? op x then
      return ← mkAppM ``Interval.emod #[a, ← positive b]
  throwError "word_interval has no bound for {x}. Supply an Interval, paired inequalities or a natAbs bound"

/-- Normalize closed endpoints, leaving the expression itself intact. -/
private def endpoints (proof : Expr) : MetaM (Expr × Expr) := do
  let tp ← inferType proof
  let_expr Interval _ lo hi := tp | throwError "expected an interval, got {tp}"
  let norm := fun e : Expr => do
    if e.hasFVar then return e
    let v ← reduce e
    -- omega recognizes elaborated numerals, not raw Int constructors.
    if v.isAppOf ``Int.ofNat || v.isAppOf ``Int.negSucc then
      if let some n := v.appArg!.rawNatLit? then
        return mkIntLit (if v.isAppOf ``Int.ofNat then Int.ofNat n else Int.negSucc n)
    return v
  return (← norm lo, ← norm hi)

private def noteInterval (x : Expr) (name : Name) : TacticM Unit := withMainContext do
  let pr ← derive x
  let (lo, hi) ← endpoints pr
  let ty ← mkAppM ``And #[← mkAppM ``LE.le #[lo, x], ← mkAppM ``LE.le #[x, hi]]
  let val ← mkAppM ``Interval.bounds #[pr]
  -- A pretty annotation is only installed after checking definitional equality.
  unless ← isDefEq ty (← inferType val) do
    throwError "the inferred interval for {x} did not type-check"
  let (_, next) ← (← getMainGoal).note name val (some ty)
  replaceMainGoal [next]

/-- Add a proved lower and upper bound to the local context. -/
elab "word_interval " t:term " as " h:ident : tactic => withMainContext do
  let e ← instantiateMVars (← elabTerm t (some (mkConst ``Int)))
  noteInterval e h.getId

private partial def candidates (goal : Expr) : MetaM (Array Expr) := do
  let target ← whnfR goal
  if let some (a, b) := sides? ``And target then
    return (← candidates a) ++ (← candidates b)
  for rel in [``LE.le, ``LT.lt] do
    if let some (lhs, rhs) := sides? rel target then
      let mut terms := #[]
      for v in [lhs, rhs] do
        if !v.hasFVar then continue
        if v.isAppOf ``Int.natAbs then terms := terms.push v.appArg!
        else
          let type ← inferType v
          if ← same type (mkConst ``Int) then terms := terms.push v
          else if ← same type (mkConst ``Nat) then terms := terms.push (toIntExpr v)
      return terms
  return #[]

private def solveBounds : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let xs ← candidates target
  let mut seen := #[]
  for x in xs do
    unless seen.contains x do
      seen := seen.push x
      try
        noteInterval x (← mkFreshUserName `interval)
      catch _ => pure ()
  evalTactic (← `(tactic| omega))

/-- Use interval inference to prove inequalities that contain nonlinear
products. Linear side conditions fall back to ordinary Presburger arithmetic. -/
elab "word_bounds" : tactic => withTransparency .default solveBounds

/-- Signed narrowing keeps the low bits, interpreted in the narrower width. -/
theorem signed_narrow {w v : Nat} (x : BitVec w) (h : v ≤ w) :
    (x.setWidth v).toInt = x.toInt.bmod (2 ^ v) := by
  rw [← BitVec.signExtend_eq_setWidth_of_le _ h,
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ h]

/-- A strict zero extension puts the entire unsigned value below the new
sign bit. Widening to the same width would not justify this rule. -/
theorem unsigned_widen {w v : Nat} (x : BitVec w) (h : w < v) :
    (x.setWidth v).toInt = x.toNat := by
  have hu := BitVec.toNat_setWidth_of_le (b := x) (Nat.le_of_lt h)
  have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show w+1 ≤ v from h)
  rw [Nat.pow_succ] at hpow
  rw [BitVec.toInt_eq_toNat_of_lt, hu]
  rw [hu]
  have := x.isLt
  omega

/-- Unlike natural subtraction, a word underflows by wrapping. Keeping
both cases in the rewrite lets the simplifier prove the guard after
normalizing casts and additions underneath it. -/
theorem unsigned_sub {w : Nat} (x y : BitVec w) :
    (x-y).toNat = if y.toNat ≤ x.toNat then x.toNat - y.toNat
      else 2^w - (y.toNat - x.toNat) := by
  split
  next h => exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr h)
  next h => exact BitVec.toNat_sub_of_lt (BitVec.lt_def.mpr (by omega))

end CryptoAutomation.Bounds

/-- Expose the integer or natural semantics of bit-vector operations.
Only remove a remainder or an underflow case after proving its guard.
Keep explicit rewrite proofs to avoid expanding large offsets such as
8,380,417 during definitional equality checks. -/
macro "word_simp" : tactic =>
  `(tactic| simp (config := { implicitDefEqProofs := false })
    (disch := first | decide | omega | word_bounds) only
    [BitVec.toInt_add, BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_neg,
     BitVec.toInt_ofNat, BitVec.toInt_ofNat', BitVec.toInt_ofInt,
     BitVec.toInt_signExtend_of_le, CryptoAutomation.Bounds.signed_narrow,
     CryptoAutomation.Bounds.unsigned_widen,
     BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.bmod_eq_of_le,
     BitVec.toNat_add, BitVec.toNat_mul, CryptoAutomation.Bounds.unsigned_sub,
     BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le, BitVec.toNat_setWidth,
     BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
     BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt, ite_eq_left, ite_eq_right])

/-- Close a word equality, requiring all residual arithmetic to check. -/
macro "word_exact" : tactic =>
  `(tactic| solve | word_simp <;> first | rfl | omega)
