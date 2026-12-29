import Lean

/-!
Regression tests for generated definitions. Elaborate one theorem or example,
check the kind of failure, and discard all changes to the command state.
This module is only needed by tests.
-/
namespace CryptoAutomation.Negative
open Lean Elab Command

private inductive Expected where
  | unsolved
  | reflexivity
  | table (row : Nat)

private def Expected.describe : Expected → String
  | .unsolved => "unsolved goals"
  | .reflexivity => "failed reflexivity"
  | .table i => s!"crypto_table failed at row {i}"

private def Expected.matches (e : Expected) (kind : Name) (text : String) : Bool :=
  match e with
  | .unsolved => kind == `Tactic.unsolvedGoals
  | .reflexivity => text.startsWith "Tactic `rfl` failed:" &&
      text.contains "is not definitionally equal to the right-hand side"
  | .table i => kind == `CryptoAutomation.tableFailure && text == s!"crypto_table failed at row {i}"

private def collect (cmd : Syntax) : CommandElabM (Array (Name × String)) := do
  let saved ← get
  try
    modify fun s => {s with messages := {}, snapshotTasks := #[]}
    let log ← Tactic.GuardMsgs.runAndCollectMessages cmd
    let mut errors := #[]
    for msg in log.toList do
      if !msg.isSilent && msg.severity == .error then
        errors := errors.push (msg.kind, ← msg.data.toString)
    return errors
  finally
    set saved

/-- A negative test must fail at the expected proof obligation.
An unused simp argument can accompany a changed goal, but can never
satisfy the check by itself. All other errors are unexpected. -/
elab "#crypto_reject " mode:ident row:(num)? " in " cmd:command : command => do
  let expected ← match mode.getId, row with
    | `unsolved, none => pure Expected.unsolved
    | `reflexivity, none => pure Expected.reflexivity
    | `table, some i => pure (Expected.table i.getNat)
    | _, _ => throwErrorAt mode "expected unsolved, reflexivity or table followed by a row"
  unless cmd.raw.isOfKind ``Parser.Command.declaration &&
      (cmd.raw[1].isOfKind ``Parser.Command.theorem || cmd.raw[1].isOfKind ``Parser.Command.example) do
    throwErrorAt cmd "crypto_reject expects a theorem or example"
  let errors ← collect cmd
  let mut found := false
  for (kind, text) in errors do
    if expected.matches kind text then
      found := true
    else unless kind == `linter.unusedSimpArgs do
      if text == expected.describe then
        throwErrorAt mode "wrong diagnostic tag for {text}"
      throwErrorAt mode "expected {expected.describe}, got {text}"
  unless found do throwErrorAt mode "missing expected failure ({expected.describe})"
  logInfoAt mode m!"Checked expected failure ({expected.describe})."

end CryptoAutomation.Negative
