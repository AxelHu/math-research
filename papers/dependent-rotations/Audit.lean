import DependentRotations
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/dependent-rotations/Audit.lean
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
    if (`DependentRotations).isPrefixOf mod then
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
  unless m == 185 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms DependentRotations.Mass.common_projection
#print axioms DependentRotations.Mass.Dominates.angle
#print axioms DependentRotations.AngleBound.projection_error
#print axioms DependentRotations.Mixing.StationaryWords.dominates
#print axioms DependentRotations.Mixing.StationaryWords.projection_step
#print axioms DependentRotations.Mixing.StationaryWords.power_drop
#print axioms DependentRotations.Mixing.CosetData.stationary_comparison
#print axioms DependentRotations.Chain.fourth_alternating_variation
#print axioms DependentRotations.Mixing.open_component_of_rotation
#print axioms DependentRotations.Mixing.rotation_initial_net
#print axioms DependentRotations.Mixing.faithful_short_nets
#print axioms DependentRotations.Mixing.local_compare_rotations
#print axioms DependentRotations.Mixing.local_rare_rotations
#print axioms DependentRotations.Mixing.closedDerived_spanned
#print axioms DependentRotations.Mixing.closedDerived_local
#print axioms DependentRotations.Mixing.compact_matrix_nets
#print axioms DependentRotations.Mixing.matrix_compare_rotations
#print axioms DependentRotations.Mixing.matrix_rare_rotations

#print axioms DependentRotations.Mixing.Single.derived_width
#print axioms DependentRotations.Mixing.Single.derived_correction
#print axioms DependentRotations.Mixing.Single.matrix_precision
#print axioms DependentRotations.Mixing.Two.exact_pair
#print axioms DependentRotations.Mixing.Two.derived_eq_closure
#print axioms DependentRotations.Mixing.Two.algebraic_properties
#print axioms DependentRotations.Mixing.Two.algebraic_pair
#print axioms DependentRotations.Mixing.Two.algebraic_precision

#print axioms DependentRotations.Mixing.Two.barrier_radius
#print axioms DependentRotations.Mixing.Two.regular_pair
#print axioms DependentRotations.Mixing.Two.uniform_lifts
#print axioms DependentRotations.Mixing.Two.tree_lift
#print axioms DependentRotations.Mixing.Two.uniform_tree
#print axioms DependentRotations.Mixing.Two.algebraic_tree
#print axioms DependentRotations.Mixing.Two.necessary_cost
#print axioms DependentRotations.Mixing.Two.algebraic_path
