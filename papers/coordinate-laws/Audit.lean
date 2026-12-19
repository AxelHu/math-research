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
  unless m == 51 do throwError "unexpected count: {m}"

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

#print axioms CoordinateLaws.Optimal.capLog_strict
#print axioms CoordinateLaws.Optimal.support_iff
#print axioms CoordinateLaws.Optimal.unique_cap_iff
#print axioms CoordinateLaws.Optimal.leadsBelow_iff
#print axioms CoordinateLaws.Optimal.squareAverage_diff
#print axioms CoordinateLaws.Optimal.GapFit.last_test
#print axioms CoordinateLaws.Optimal.GapFit.block
#print axioms CoordinateLaws.Optimal.GapFit.sandwich
#print axioms CoordinateLaws.Optimal.GapFit.nine_tests
#print axioms CoordinateLaws.Optimal.tail_surcharge
#print axioms CoordinateLaws.Optimal.tail_decomposition
#print axioms CoordinateLaws.Optimal.stability_budget
#print axioms CoordinateLaws.Optimal.four_rigidity

#print axioms CoordinateLaws.Optimal.cap_stationary_window
#print axioms CoordinateLaws.Optimal.cap_one_advantage
#print axioms CoordinateLaws.Optimal.cap_one_necessary
#print axioms CoordinateLaws.Optimal.cap_one_exclusion

#print axioms CoordinateLaws.Optimal.equal_slope_max
#print axioms CoordinateLaws.Optimal.max_between
#print axioms CoordinateLaws.Optimal.count_active
#print axioms CoordinateLaws.Optimal.count_caps_upper
#print axioms CoordinateLaws.Optimal.GapFit.separated_iff
#print axioms CoordinateLaws.Optimal.GapFit.chain
#print axioms CoordinateLaws.Optimal.regularGap.count
#print axioms CoordinateLaws.Optimal.four_prefix_count
#print axioms CoordinateLaws.Optimal.count_three_gaps
#print axioms CoordinateLaws.Optimal.four_height_count
#print axioms CoordinateLaws.Optimal.rounded_upper
#print axioms CoordinateLaws.Optimal.rounded_budget
#print axioms CoordinateLaws.Optimal.three_integers
#print axioms CoordinateLaws.Optimal.inverse_offset_bound
#print axioms CoordinateLaws.Optimal.Rounding.binary_lower
#print axioms CoordinateLaws.Optimal.Rounding.Competitive.right
#print axioms CoordinateLaws.Optimal.Rounding.Competitive.exchange
#print axioms CoordinateLaws.Optimal.Rounding.Competitive.down
#print axioms CoordinateLaws.Optimal.Rounding.move_inside
#print axioms CoordinateLaws.Optimal.Rounding.BinaryModel.lower
#print axioms CoordinateLaws.Optimal.Rounding.eight_reduction
#print axioms CoordinateLaws.Optimal.Rounding.eight_and_three
#print axioms CoordinateLaws.Optimal.Rounding.penalty_transport
#print axioms CoordinateLaws.Optimal.Rounding.mem_choices
#print axioms CoordinateLaws.Optimal.Rounding.eight_choices
#print axioms CoordinateLaws.Optimal.Rounding.finite_rounding

#print axioms CoordinateLaws.Optimal.Rounding.row_tolerance
#print axioms CoordinateLaws.Optimal.Rounding.scale_bound
#print axioms CoordinateLaws.Optimal.Rounding.localize
#print axioms CoordinateLaws.Optimal.Rounding.direct_cost
#print axioms CoordinateLaws.Optimal.Rounding.candidateBox_card
#print axioms CoordinateLaws.Optimal.Rounding.candidate_box
#print axioms CoordinateLaws.Optimal.Rounding.direct_rounding
