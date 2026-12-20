import QuarterGap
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
    if (`QuarterGap).isPrefixOf mod then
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
  unless modules == 19 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms QuarterGap.Law.label_entropy
#print axioms QuarterGap.Law.bucket_mean
#print axioms QuarterGap.Shells.collision
#print axioms QuarterGap.transverse
#print axioms QuarterGap.spatial_window
#print axioms QuarterGap.explicit_window
#print axioms QuarterGap.high_rate
#print axioms QuarterGap.quarter_from_trials
#print axioms QuarterGap.peak_order
#print axioms QuarterGap.exact_profile
