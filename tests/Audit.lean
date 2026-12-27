import Lean
import MlKem

/-! Audit every theorem declared by a library module, including private helpers. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for moduleName in env.header.moduleNames, data in env.header.moduleData do
    if !(`MlKem).isPrefixOf moduleName then continue
    for name in data.constNames do
      let some ci := env.find? name | throwError "unknown declaration {name}"
      if ci.isAxiom then throwError "unexpected axiom {name}"
      if !ci.isTheorem then continue
      count := count + 1
      let axioms ← liftCoreM <| collectAxioms name
      for ax in axioms do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
  if count == 0 then throwError "no theorems checked"
  logInfo m!"Audited {count} theorem declarations, including generated helpers."

#print axioms MlKem.ntt_eq_direct
#print axioms MlKem.product_correct
#print axioms MlKem.Stage.loop_eq_layer
#print axioms MlKem.Machine.forward_direct
#print axioms MlKem.Machine.inverse_forward
#print axioms MlKem.Machine.product_correct
#print axioms MlKem.Machine.accumulate_correct
#print axioms MlKem.AVX2.forward_direct
#print axioms MlKem.AVX2.inverse_portable
#print axioms MlKem.Source.product_correct
#print axioms MlKem.Source.Simd.product_correct
