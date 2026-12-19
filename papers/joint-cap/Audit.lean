import JointCap
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/joint-cap/Audit.lean
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`JointCap).isPrefixOf mod then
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
  unless m == 103 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms JointCap.Family.valid_system
#print axioms JointCap.Family.atPoint_bind
#print axioms JointCap.Family.Valid.bind
#print axioms JointCap.Family.first_exists
#print axioms JointCap.Family.First.valid
#print axioms JointCap.Family.First.duration
#print axioms JointCap.Family.First.preserves
#print axioms JointCap.Family.First.pos
#print axioms JointCap.Family.dist_step
#print axioms JointCap.Family.transport_dist
#print axioms JointCap.Near.relax
#print axioms JointCap.Near.pull
#print axioms JointCap.Near.compact_tube
#print axioms JointCap.hit_adj
#print axioms JointCap.charge
#print axioms JointCap.gridEntropy_eq
#print axioms JointCap.grid_admissible
#print axioms JointCap.grid_mean
#print axioms JointCap.grid_certificate
#print axioms JointCap.grid_moment_zero
#print axioms JointCap.grid_pressure_zero
#print axioms JointCap.grid_pressure_certificate
#print axioms JointCap.grid_mean_lower
#print axioms JointCap.grid_pressure_lower
#print axioms JointCap.grid_root_upper
#print axioms JointCap.tilt
#print axioms JointCap.stopped_certificate
#print axioms JointCap.stopped_pressure
#print axioms JointCap.greedy
#print axioms JointCap.Heavy.remaining
#print axioms JointCap.Heavy.cover
#print axioms JointCap.grid_peak_exists
#print axioms JointCap.grid_peak_zero
#print axioms JointCap.grid_peak_lower
#print axioms JointCap.grid_peak_certificate

#print axioms JointCap.one_measure
#print axioms JointCap.shannon_one_measure
#print axioms JointCap.OneMeasure.compact_deletion
#print axioms JointCap.peak_one_measure
#print axioms JointCap.grid_one_scale
#print axioms JointCap.StoppedGrids.peak_one_scale

#print axioms JointCap.small_local_criterion
#print axioms JointCap.grid_all_scales
#print axioms JointCap.grid_full_accuracy

#print axioms JointCap.small_tube_laws
#print axioms JointCap.StrictCharges.small_laws
