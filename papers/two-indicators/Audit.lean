import TwoIndicators
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building TwoIndicators. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TwoIndicators).isPrefixOf mod then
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
  unless modules == 24 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms TwoIndicators.disjoint_maximum
#print axioms TwoIndicators.exact_profile
#print axioms TwoIndicators.ratioAt_strict
#print axioms TwoIndicators.profile_peak
#print axioms TwoIndicators.profile_unimodal
#print axioms TwoIndicators.peak_location
#print axioms TwoIndicators.height_ratio
#print axioms TwoIndicators.cost_interval
#print axioms TwoIndicators.strict_gain
#print axioms TwoIndicators.uniform_value
#print axioms TwoIndicators.equal_cost_forced
#print axioms TwoIndicators.equal_model
#print axioms TwoIndicators.optimal_model
#print axioms TwoIndicators.raw_equal_maximum
#print axioms TwoIndicators.raw_arbitrary_maximum
#print axioms TwoIndicators.strict_improvement

#print axioms TwoIndicators.split_numerator
#print axioms TwoIndicators.disjoint_supremum
#print axioms TwoIndicators.score_identity
#print axioms TwoIndicators.probability_coordinates
#print axioms TwoIndicators.probability_witness
#print axioms TwoIndicators.probability_equal_maximum
#print axioms TwoIndicators.probability_maximum
#print axioms TwoIndicators.measurable_height
