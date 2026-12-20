import DelayedFibres
import Lean.Util.CollectAxioms

/-! Traverse the proof modules and the root import of Preprint #250. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DelayedFibres).isPrefixOf mod then
      let mut count := 0
      let mut thms := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => thms := thms + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        count := count + 1
      logInfo m!"{mod} has {count} constants and {thms} proof constants"
      modules := modules + 1
      declarations := declarations + count
      proofs := proofs + thms
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 10 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants"
  logInfo m!"Dependencies {audit.axioms}"

#print axioms DelayedFibres.same_key
#print axioms DelayedFibres.resample_posterior
#print axioms DelayedFibres.conditional_anchor
#print axioms DelayedFibres.anchored_sum
#print axioms DelayedFibres.split_cost
#print axioms DelayedFibres.split_loss
#print axioms DelayedFibres.coarsening_cost
#print axioms DelayedFibres.processing
#print axioms DelayedFibres.remove_noise
#print axioms DelayedFibres.recovered_pair
#print axioms DelayedFibres.no_conflict
#print axioms DelayedFibres.step_exact
#print axioms DelayedFibres.terminal_count
#print axioms DelayedFibres.visible_count
