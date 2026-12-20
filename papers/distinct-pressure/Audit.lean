import DistinctPressure
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/distinct-pressure/Audit.lean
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
    if (`DistinctPressure).isPrefixOf mod then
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
  unless m == 88 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms DistinctPressure.Profile.pressure_and_dimensions
#print axioms DistinctPressure.Profile.Tests.rate
#print axioms DistinctPressure.Profile.Tests.information_le
#print axioms DistinctPressure.Defect.unique_zero
#print axioms DistinctPressure.Defect.upper_box_at_most
#print axioms DistinctPressure.Defect.pressure_dimension
#print axioms DistinctPressure.Scale.dimension_of_guards
#print axioms DistinctPressure.CollisionSum.entropy_le_of_product_collision
#print axioms DistinctPressure.CollisionSum.conditional_le_of_hamming
#print axioms DistinctPressure.CollisionSum.collision_of_neighbors
#print axioms DistinctPressure.CollisionSum.cumulative_guard_budget
#print axioms DistinctPressure.Scale.part_diameter
#print axioms DistinctPressure.Scale.part_separation
#print axioms DistinctPressure.Scale.guarded_dyadic_tail
#print axioms DistinctPressure.Scale.Trials.scales
#print axioms DistinctPressure.Scale.HasRows.toScales
#print axioms DistinctPressure.Defect.HasScales.canRead
#print axioms DistinctPressure.Defect.pressure_nonpos_of_scales
#print axioms DistinctPressure.StationaryFamily.ae_disjoint
#print axioms DistinctPressure.independent_bernoulli_words
#print axioms DistinctPressure.uniform_analytic_jets
#print axioms DistinctPressure.bernoulli_marker_jet_recognition
#print axioms DistinctPressure.Nonbacktracking.Graph.core
#print axioms DistinctPressure.Nonbacktracking.Graph.Core.next
#print axioms DistinctPressure.Nonbacktracking.Graph.State.two
#print axioms DistinctPressure.projective_of_two_monomials
#print axioms DistinctPressure.Linearization.operator_conditions
#print axioms DistinctPressure.linearized_marker_jet_recognition
#print axioms DistinctPressure.geometric_marker_jet_recognition
