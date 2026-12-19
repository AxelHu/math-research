import CoordinateLaws
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/coordinate-laws/Audit.lean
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
    if (`CoordinateLaws).isPrefixOf mod then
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
  unless m == 32 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms CoordinateLaws.prob_sum
#print axioms CoordinateLaws.entropy_eq
#print axioms CoordinateLaws.pressure_eq
#print axioms CoordinateLaws.extract
#print axioms CoordinateLaws.extract_infinity
#print axioms CoordinateLaws.row_extraction
#print axioms CoordinateLaws.row_infinity
#print axioms CoordinateLaws.rowError_vanish
#print axioms CoordinateLaws.moment_abel
#print axioms CoordinateLaws.extract_threshold
#print axioms CoordinateLaws.threshold_zero
#print axioms CoordinateLaws.threshold_one
#print axioms CoordinateLaws.optimal_order
#print axioms CoordinateLaws.realize_counts
#print axioms CoordinateLaws.sharp_row_extraction

#print axioms CoordinateLaws.Optimal.improve
#print axioms CoordinateLaws.Optimal.cap_improves
#print axioms CoordinateLaws.Optimal.prefix_improves
#print axioms CoordinateLaws.Optimal.strict_gain
#print axioms CoordinateLaws.Optimal.optimal_cap
#print axioms CoordinateLaws.Optimal.optimal_prefix
#print axioms CoordinateLaws.Optimal.optimal_shape
#print axioms CoordinateLaws.Optimal.finite_maximum
#print axioms CoordinateLaws.Optimal.exact_loss
#print axioms CoordinateLaws.Optimal.row_difference
#print axioms CoordinateLaws.Optimal.optimal_rows
#print axioms CoordinateLaws.Optimal.exact_rows

#print axioms CoordinateLaws.Optimal.slope_mono
#print axioms CoordinateLaws.Optimal.left_vertex
#print axioms CoordinateLaws.Optimal.right_vertex
#print axioms CoordinateLaws.Optimal.gap_step
#print axioms CoordinateLaws.Optimal.loss_value
#print axioms CoordinateLaws.Optimal.vertex_dominates
#print axioms CoordinateLaws.Optimal.worst_order
#print axioms CoordinateLaws.Optimal.vertices_le_pool
#print axioms CoordinateLaws.Optimal.pool_le_rows
#print axioms CoordinateLaws.Optimal.vertices_le_rows
#print axioms CoordinateLaws.Optimal.strictly_dominated
#print axioms CoordinateLaws.Optimal.loss_zero
#print axioms CoordinateLaws.Optimal.loss_one
#print axioms CoordinateLaws.Optimal.every_worst_order
