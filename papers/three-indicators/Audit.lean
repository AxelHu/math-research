import ThreeIndicators
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building ThreeIndicators. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ThreeIndicators).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      modules := modules+1
      decls := decls+n
      proofs := proofs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 48 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms ThreeIndicators.exact_calculation
#print axioms ThreeIndicators.sharp_calculation
#print axioms ThreeIndicators.sharp_lower_calculation
#print axioms ThreeIndicators.fifth_calculation
#print axioms ThreeIndicators.valid_sound
#print axioms ThreeIndicators.polynomial_strict
#print axioms ThreeIndicators.majorant_bound
#print axioms ThreeIndicators.majorant_strict
#print axioms ThreeIndicators.clock_bound
#print axioms ThreeIndicators.clock_strict
#print axioms ThreeIndicators.assignment_maximum
#print axioms ThreeIndicators.integral_score
#print axioms ThreeIndicators.measurable_bound
#print axioms ThreeIndicators.measurable_rigidity
#print axioms ThreeIndicators.probability_witness
#print axioms ThreeIndicators.K_bound
#print axioms ThreeIndicators.K_strict
#print axioms ThreeIndicators.K_arbitrary
#print axioms ThreeIndicators.equal_height_maximum
#print axioms ThreeIndicators.clock_best
#print axioms ThreeIndicators.line_estimates
#print axioms ThreeIndicators.gamma_best
#print axioms ThreeIndicators.delta_best
#print axioms ThreeIndicators.Priority.interval_sum
#print axioms ThreeIndicators.Priority.inversion
#print axioms ThreeIndicators.Priority.weighted_holder
#print axioms ThreeIndicators.Priority.integral_expansion
#print axioms ThreeIndicators.Priority.chosen_disjoint
#print axioms ThreeIndicators.Priority.expected_spend
#print axioms ThreeIndicators.Priority.priority_bound
