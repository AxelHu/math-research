import TableFrequencies
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/table-frequencies/Audit.lean
CollectAxioms traverses types and proof terms, including imported dependencies.
Use leanchecker to replay each module after the audit.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TableFrequencies).isPrefixOf mod then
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
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 17 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms TableFrequencies.plane_identity
#print axioms TableFrequencies.plane_lower
#print axioms TableFrequencies.curvature_nonneg
#print axioms TableFrequencies.combine_moments
#print axioms TableFrequencies.bias_strict
#print axioms TableFrequencies.Grid.seven
#print axioms TableFrequencies.Grid.spacing
#print axioms TableFrequencies.Grid.Band.nearby
#print axioms TableFrequencies.Grid.seven_from_band
#print axioms TableFrequencies.UniformFrequency.bounded_gaps
#print axioms TableFrequencies.coded_frequencies
#print axioms TableFrequencies.Steps.drop_iff_boxes
#print axioms TableFrequencies.Steps.local_iff_boxes
#print axioms TableFrequencies.Steps.local_certifies_decrease
#print axioms TableFrequencies.Steps.noGain_iff_box
#print axioms TableFrequencies.Steps.tie_forces_midpoint
