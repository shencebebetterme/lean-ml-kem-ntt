import Lean

/-!
Kernel-checked certificates for finite tables. The proof path constructs a
Boolean universal check and uses kernel reduction. A separate diagnostic
path looks for a concrete failed row only after a proof attempt has failed.
-/
namespace CryptoAutomation.Table

theorem range {n : Nat} {p : Nat → Prop} [DecidablePred p]
    (ok : (List.range n).all (fun i => decide (p i)) = true) :
    ∀ i, i < n → p i := by
  simpa only [List.all_eq_true, List.mem_range, decide_eq_true_eq] using ok

theorem fin {n : Nat} {p : Fin n → Prop} [DecidablePred p]
    (ok : (List.finRange n).all (fun i => decide (p i)) = true) :
    ∀ i, p i := by
  simpa only [List.all_eq_true, List.mem_finRange, forall_const, decide_eq_true_eq] using ok

theorem dependent {n : Nat} {p : ∀ i, i < n → Prop} [∀ i h, Decidable (p i h)]
    (ok : (List.finRange n).all (fun i => decide (p i.val i.isLt)) = true) :
    ∀ i h, p i h := by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ok ⟨i, hi⟩ (List.mem_finRange _))

theorem members {α : Type} {xs : List α} {p : α → Prop} [DecidablePred p]
    (ok : xs.all (fun x => decide (p x)) = true) : ∀ x ∈ xs, p x := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using ok

open Lean Meta Elab Tactic

private def firstFailure (target : Expr) : MetaM (Option MessageData) := do
  let some (_, lhs, _) := target.eq? | return none
  let_expr List.all α xs check := lhs | return none
  if lhs.hasFVar || lhs.hasMVar then return none
  let negated ← withLocalDeclD `row α fun x =>
    mkLambdaFVars #[x] (mkApp (mkConst ``Bool.not) (mkApp check x))
  let query ← mkAppM ``List.find? #[negated, xs]
  let result ← withTransparency .all (whnf query)
  let_expr some _ bad := result | return none
  let row ← if α.isAppOf ``Fin then mkAppM ``Fin.val #[bad] else pure bad
  let value ← withTransparency .all (reduce row)
  return some m!"{value}"

private def checkTable : TacticM Unit := withMainContext do
  try
    withoutRecover <| evalTactic (← `(tactic| first
      | apply CryptoAutomation.Table.range
      | apply CryptoAutomation.Table.fin
      | apply CryptoAutomation.Table.dependent
      | apply CryptoAutomation.Table.members))
  catch _ =>
    throwError "crypto_table expects a bounded Nat, Fin, or list membership goal"
  let certificate ← instantiateMVars (← getMainTarget)
  if certificate.hasFVar then
    throwError "crypto_table requires a closed table after specialization"
  try
    withoutRecover <| evalTactic (← `(tactic| decide +kernel))
  catch e =>
    let failure ← try firstFailure certificate catch _ => pure none
    if let some row := failure then
      throwError (MessageData.tagged `CryptoAutomation.tableFailure m!"crypto_table failed at row {row}")
    throw e

/-- Prove a closed finite table by kernel reduction. Reports the first
failing value for reducible checks on concrete tables. -/
elab "crypto_table" : tactic =>
  withOptions (fun opts => maxRecDepth.set opts (max 4096 (maxRecDepth.get opts)))
    checkTable

end CryptoAutomation.Table
