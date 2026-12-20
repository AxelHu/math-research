import FiniteHeightDeficit
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building FiniteHeightDeficit. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FiniteHeightDeficit).isPrefixOf mod then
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
  unless modules == 22 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms FiniteHeightDeficit.ray_count
#print axioms FiniteHeightDeficit.clear_half
#print axioms FiniteHeightDeficit.support_rectangle
#print axioms FiniteHeightDeficit.norm_rectangle
#print axioms FiniteHeightDeficit.many_rectangles
#print axioms FiniteHeightDeficit.deficit_continuous
#print axioms FiniteHeightDeficit.cell_area
#print axioms FiniteHeightDeficit.square_lower
#print axioms FiniteHeightDeficit.column_loss
#print axioms FiniteHeightDeficit.column_loss_positive
#print axioms FiniteHeightDeficit.weighted_tangent
#print axioms FiniteHeightDeficit.weighted_chord
#print axioms FiniteHeightDeficit.cubes
#print axioms FiniteHeightDeficit.profile_formula
#print axioms FiniteHeightDeficit.profile_concave
#print axioms FiniteHeightDeficit.profile_mono
#print axioms FiniteHeightDeficit.knot_step
#print axioms FiniteHeightDeficit.intercept_bounds
#print axioms FiniteHeightDeficit.atomic_sum
#print axioms FiniteHeightDeficit.crossing_bound
#print axioms FiniteHeightDeficit.product_envelope
#print axioms FiniteHeightDeficit.Six.sign_change
#print axioms FiniteHeightDeficit.Six.no_two_by_three
