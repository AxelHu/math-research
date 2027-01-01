import Lean.Util.CollectAxioms
import RMGreen
import RMExit
import RMTimeout
import RMMode
import RMWitness
import RMPlateau

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `RMGreen,
    `RMExit,
    `RMTimeout,
    `RMMode,
    `RMWitness,
    `RMPlateau
  ]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      modules := modules + 1
      let mut count := 0
      for n in data.constNames do
        let some info := env.checked.get.find? n | throwError "missing {n}"
        if info.isUnsafe then throwError "unsafe {n}"
        match info with
        | .axiomInfo _ => throwError "local axiom {n}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect n).run env).run state
        state := st
      proofs := proofs + count
      logInfo m!"AUDIT {mod} {count} proof constants"
  unless modules == targets.length do throwError "module count {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check RareSteps.occupation
#check RareSteps.squeeze_exit
#check RareSteps.rare_exit
#check RareSteps.survival_bound
#check RareSteps.overshoot
#check RareSteps.factor
#check RareSteps.single_mode
#check RareSteps.remainder
#check RareSteps.root_estimates
#check RareSteps.coefficient_lower
#check RareSteps.witness_width
#check RareSteps.detected
#check RareSteps.plateau_witness
#check RareSteps.filtered
#check RareSteps.positive_filter
#print axioms RareSteps.occupation
#print axioms RareSteps.survival_bound
#print axioms RareSteps.overshoot
#print axioms RareSteps.plateau_witness
#print axioms RareSteps.coefficient_lower
#print axioms RareSteps.detected
#print axioms RareSteps.filtered
