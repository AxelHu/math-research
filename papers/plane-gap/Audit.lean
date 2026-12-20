import PlaneGap
import Lean.Util.CollectAxioms

/-! Audit all local declarations, including generated constants. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PlaneGap).isPrefixOf mod then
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
  unless modules == 35 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms PlaneGap.Law.posterior_bound
#print axioms PlaneGap.efron_stein
#print axioms PlaneGap.given_replace
#print axioms PlaneGap.Schedule.variance_sum
#print axioms PlaneGap.Shift.finite_variance
#print axioms PlaneGap.Shift.haar_variance
#print axioms PlaneGap.Law.exponential_cost
#print axioms PlaneGap.Shift.exponential_average
#print axioms PlaneGap.simultaneous
#print axioms PlaneGap.Shift.translated_tests
#print axioms PlaneGap.Shift.translated_variance
#print axioms PlaneGap.Reports.proxy_cost
#print axioms PlaneGap.Reports.lower_tail
#print axioms PlaneGap.Reports.visible
