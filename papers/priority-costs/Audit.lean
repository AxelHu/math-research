import PriorityCosts
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building PriorityCosts. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PriorityCosts).isPrefixOf mod then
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
  unless modules == 9 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms PriorityCosts.alt_subset
#print axioms PriorityCosts.isolate
#print axioms PriorityCosts.extract
#print axioms PriorityCosts.score_first
#print axioms PriorityCosts.projected_eight
#print axioms PriorityCosts.projected_nine
#print axioms PriorityCosts.defect
#print axioms PriorityCosts.negative_mass
#print axioms PriorityCosts.eta_bounds
#print axioms PriorityCosts.forced_bounds
#print axioms PriorityCosts.no_eight_load
#print axioms PriorityCosts.projection_lower
#print axioms PriorityCosts.projected_distance
#print axioms PriorityCosts.forced
#print axioms PriorityCosts.no_concentration
#print axioms PriorityCosts.signed_interval
#print axioms PriorityCosts.excluded_order
