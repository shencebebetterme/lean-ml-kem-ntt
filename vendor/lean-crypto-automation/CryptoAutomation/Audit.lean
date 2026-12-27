import Lean

/-!
Two CI gates. The module check uses provenance recorded by Lean, including
private names. The root check follows all dependencies of named proofs,
including proofs from the current file.
-/
namespace CryptoAutomation.Audit
open Lean Elab Command

/-- The allowlist is fixed, so an audit cannot silently learn new axioms. -/
def allowed : List Name := [`propext, `Quot.sound, `Classical.choice]

private def auditTheorem (name : Name) : CommandElabM Unit := do
  let axioms ← collectAxioms name
  for ax in axioms do
    unless allowed.contains ax do
      throwError "crypto audit failed: {name} depends on {ax}"

private def checkImported (moduleRoot : Name) : CommandElabM Nat := do
  let env ← getEnv
  let mut count := 0
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    unless moduleRoot.isPrefixOf moduleName do continue
    for name in data.constNames do
      let some ci := env.find? name | throwError "missing declaration {name}"
      if ci.isAxiom then throwError "crypto audit failed: {moduleName} declares axiom {name}"
      unless ci.isTheorem do continue
      auditTheorem name
      count := count + 1
  if count == 0 then throwError "crypto audit found no imported theorems under {moduleRoot}"
  return count

/-- Check every theorem from imported modules matching a module prefix.
Applications typically put this in a separate file that imports their root. -/
elab "#crypto_audit " prefixes:ident+ : command => do
  for moduleRoot in prefixes do
    let count ← withRef moduleRoot <| checkImported moduleRoot.getId
    logInfoAt moduleRoot m!"Audited {count} theorem declarations under {moduleRoot.getId}, including generated helpers."

/-- Audit explicit theorem roots, including declarations in this module. -/
elab "#crypto_roots " "[" roots:ident,+ "]" : command => do
  for root in roots.getElems do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo root
    let some ci := (← getEnv).find? name | throwErrorAt root "unknown declaration {name}"
    unless ci.isTheorem do throwErrorAt root "crypto audit expects a theorem, got {name}"
    withRef root <| auditTheorem name
  logInfo m!"Audited {roots.getElems.size} explicit theorem roots."

end CryptoAutomation.Audit
