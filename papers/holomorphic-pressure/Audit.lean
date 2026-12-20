import ProjectiveMultipliers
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
    if (`ProjectiveMultipliers).isPrefixOf mod then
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
  unless modules == 16 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms ProjectiveMultipliers.nonreal_five
#print axioms ProjectiveMultipliers.multiplier_nonreal
#print axioms ProjectiveMultipliers.positive_table
#print axioms ProjectiveMultipliers.testSpace_bound
#print axioms ProjectiveMultipliers.matrix_table
#print axioms ProjectiveMultipliers.test_suffices
#print axioms ProjectiveMultipliers.avoid_finite
#print axioms ProjectiveMultipliers.group_probe
#print axioms ProjectiveMultipliers.positive_connectors
#print axioms ProjectiveMultipliers.layer_detection
#print axioms ProjectiveMultipliers.layer_table
#print axioms ProjectiveMultipliers.exact_length_connectors
#print axioms ProjectiveMultipliers.four_traces
#print axioms ProjectiveMultipliers.four_commutators
#print axioms ProjectiveMultipliers.eigenbasis
#print axioms ProjectiveMultipliers.balanced_data
#print axioms ProjectiveMultipliers.prescribed_length

#print axioms ProjectiveMultipliers.six_real
#print axioms ProjectiveMultipliers.six_normalized
#print axioms ProjectiveMultipliers.eight_fail
