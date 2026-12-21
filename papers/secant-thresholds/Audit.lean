import SecantThresholds
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check every project declaration and its transitive dependencies. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SecantThresholds).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        if ci.isPartial then throwError "partial {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      count := count+n
      proof := proof+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 1 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms SecantThresholds.card_from_cover
#print axioms SecantThresholds.radius_pos
#print axioms SecantThresholds.radius_add
#print axioms SecantThresholds.coarse_cover
#print axioms SecantThresholds.transport
#print axioms SecantThresholds.bounded_sizes
#print axioms SecantThresholds.table_le
#print axioms SecantThresholds.attained
#print axioms SecantThresholds.optimum_pos
#print axioms SecantThresholds.optimum_mono
#print axioms SecantThresholds.mem_hits
#print axioms SecantThresholds.mem_localTable
#print axioms SecantThresholds.Orbit.B_pos
#print axioms SecantThresholds.Orbit.A_pos
#print axioms SecantThresholds.Orbit.M_pos
#print axioms SecantThresholds.Orbit.A_mono
#print axioms SecantThresholds.Orbit.M_le_A
#print axioms SecantThresholds.Orbit.A_le_shift
#print axioms SecantThresholds.Orbit.cylinder_bound
#print axioms SecantThresholds.Orbit.ball_bound
#print axioms SecantThresholds.Orbit.subproduct
#print axioms SecantThresholds.fixed_block
#print axioms SecantThresholds.rate_limit
#print axioms SecantThresholds.delayed_limit
#print axioms SecantThresholds.late_record
#print axioms SecantThresholds.logCount_nonneg
#print axioms SecantThresholds.logCount_le
#print axioms SecantThresholds.record_ratio
#print axioms SecantThresholds.Orbit.log_mono
#print axioms SecantThresholds.Orbit.log_subproduct
#print axioms SecantThresholds.Orbit.limits
#print axioms SecantThresholds.Orbit.record_tables
