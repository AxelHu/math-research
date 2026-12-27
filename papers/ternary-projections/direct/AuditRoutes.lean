import GridLift
import BlockTests
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check both direct proofs and the boundary between their dependencies. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`TriadicBase, `PartitionNames, `BlockTests, `TriadicLaw, `GridLift] do
    let some index := env.getModuleIdx? mod | throwError "missing module {mod}"
    let data := env.header.moduleData[index.toNat]!
    let mut proofs := 0
    for name in data.constNames do
      let some ci := env.checked.get.find? name | throwError "missing declaration {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      if ci.isPartial then
        let .str parent "_unsafe_rec" := name | throwError "partial declaration {name}"
        let some (.defnInfo body) := env.checked.get.find? parent |
          throwError "missing total parent of {name}"
        unless body.safety == .safe do throwError "non-total {parent}"
      else
        for dep in ci.getUsedConstantsAsSet do
          if let .str _ "_unsafe_rec" := dep then
            throwError "{name} uses compiler auxiliary {dep}"
      match ci with
      | .axiomInfo _ => throwError "extra axiom {name}"
      | .thmInfo _ => proofs := proofs + 1
      | _ => pure ()
      let (_, st) := ((CollectAxioms.collect name).run env).run audit
      audit := st
    unless proofs > 0 do throwError "no theorems in {mod}"
    modules := modules + 1
    allProofs := allProofs + proofs
    allCount := allCount + data.constNames.size
    logInfo m!"CHECKED {mod} {data.constNames.size} declarations / {proofs} proof constants"
  for a in audit.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throwError "unexpected axiom {a}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {allCount} declarations / {allProofs} proof constants {audit.axioms}"

/-- Check the transitive type and value dependencies of each final theorem.
The two proofs deliberately share the base estimates and the library. -/
private def separateRoutes (env : Environment) (goal : Name) (exclude : Array Name)
    (other : Array Name) (required : Array Name) : Elab.Command.CommandElabM Unit := do
  let (_, st) := ((CollectAxioms.collect goal).run env).run {}
  for name in required do
    unless st.visited.contains name do throwError "{goal} misses {name}"
  for name in exclude do
    unless (env.checked.get.find? name).isSome do throwError "unknown test name {name}"
    if st.visited.contains name then throwError "{goal} uses {name}"
  for mod in other do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      if st.visited.contains name then throwError "{goal} uses {name} from {mod}"
  logInfo m!"ROUTE_PASS {goal} excludes {exclude.size} earlier results and {other}"

run_cmd do
  let env ← getEnv
  let exclude := #[
    `CutOverlaps.Dictionary.MetricCode.general,
    `CutOverlaps.Dictionary.MetricCode.arbitrary_formula,
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.legal,
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.exact_projection,
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.bracket,
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Scalar.projected_series,
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Scalar.dimension_eq,
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Scalar.rational]
  separateRoutes env
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.direct_input
    exclude #[`PartitionNames, `TriadicLaw, `GridLift]
    #[`CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.list_entropy,
      `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.test_limit]
  separateRoutes env
    `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.grid_input
    exclude #[`BlockTests]
    #[`CutOverlaps.GridNames.almost_sure,
      `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.lift_loss,
      `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.neighbor_loss]

#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.series_control
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.series_control
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.series_split
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.series_split
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.split_value
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.split_value
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.entropy_subadditive
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.entropy_subadditive
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.rate
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.rate
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.residue_rate
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.residue_rate
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.limitD_le_one
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.limitD_le_one
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.test_limit
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.test_limit
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.list_entropy
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.list_entropy
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.near_ends
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.near_ends
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.exact_inside
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.exact_inside
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.inside_nearby
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.inside_nearby
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.nearby_mean
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.nearby_mean
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.ball_cost
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.ball_cost
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.dimension_from_blocks
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.dimension_from_blocks
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.direct_input
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.direct_input
#check CutOverlaps.GridNames.mean
#print axioms CutOverlaps.GridNames.mean
#check CutOverlaps.GridNames.almost_sure
#print axioms CutOverlaps.GridNames.almost_sure
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.circle_ergodic
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.circle_ergodic
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.with_carry
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.with_carry
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.refinement
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.refinement
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.carry_budget
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.carry_budget
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.terminal_copy
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.terminal_copy
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.in_region
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.in_region
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.grid_budget
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.grid_budget
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.circle_typical
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.circle_typical
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.lift_loss
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.lift_loss
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.neighbor_loss
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.neighbor_loss
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.comparison
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.comparison
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.three_masses
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.three_masses
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.line_typical
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.line_typical
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.triadic_limit
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.triadic_limit
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.dimension_from_grid
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.dimension_from_grid
#check CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.grid_input
#print axioms CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.Direct.Triadic.grid_input
