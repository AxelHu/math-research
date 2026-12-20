import RareLevels
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations and the two modules imported from preprint 202. Run after building RareLevels. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RareLevels).isPrefixOf mod || (`TwoIndicators).isPrefixOf mod then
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
  unless modules == 38 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms TwoIndicators.profile_le_mixture
#print axioms RareLevels.binary_bound
#print axioms RareLevels.Sample.beats_two
#print axioms RareLevels.Sample.attained_cost
#print axioms RareLevels.Sample.gain_lower
#print axioms RareLevels.Sample.ratio_upper
#print axioms RareLevels.extract_scales
#print axioms RareLevels.spike_value
#print axioms RareLevels.disjoint_spikes
#print axioms RareLevels.criterion
#print axioms RareLevels.near_axis
#print axioms RareLevels.tail_axis
#print axioms RareLevels.paste
#print axioms RareLevels.adaptive_deletion
#print axioms RareLevels.full_deletion
#print axioms RareLevels.cone_bound
#print axioms RareLevels.common_row
#print axioms RareLevels.paired_margin
#print axioms RareLevels.Two.level_charge
#print axioms RareLevels.Two.paired_bound
#print axioms RareLevels.Two.Rows.raw_feasible
#print axioms RareLevels.Two.Rows.objective_identity
#print axioms RareLevels.Two.Rows.raw_bound
#print axioms RareLevels.Two.region_binary
#print axioms RareLevels.Two.Rows.finite_correction
