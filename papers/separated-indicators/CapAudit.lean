import SeparatedIndicators.CappedIndicators
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building SeparatedIndicators.CappedIndicators. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SeparatedIndicators).isPrefixOf mod then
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

#print axioms SeparatedIndicators.Obstacle.cost_change
#print axioms SeparatedIndicators.Obstacle.single_loss
#print axioms SeparatedIndicators.Obstacle.cap_residual
#print axioms SeparatedIndicators.Obstacle.gain
#print axioms SeparatedIndicators.Obstacle.box_minimum
#print axioms SeparatedIndicators.Obstacle.witness
#print axioms SeparatedIndicators.Obstacle.geometric_weights
#print axioms SeparatedIndicators.Obstacle.long_loss
#print axioms SeparatedIndicators.Obstacle.score_average
#print axioms SeparatedIndicators.Obstacle.terminal_mean
#print axioms SeparatedIndicators.Obstacle.rescue
#print axioms SeparatedIndicators.Obstacle.gap_mean
#print axioms SeparatedIndicators.Obstacle.lifted_mean
#print axioms SeparatedIndicators.Obstacle.raised_price
#print axioms SeparatedIndicators.Obstacle.tag_assignment
#print axioms SeparatedIndicators.Obstacle.tag_gain
#print axioms SeparatedIndicators.Obstacle.tagged_lower
#print axioms SeparatedIndicators.Obstacle.clipped_le
#print axioms SeparatedIndicators.Obstacle.difference_bound
#print axioms SeparatedIndicators.Obstacle.row_green
#print axioms SeparatedIndicators.Obstacle.inverse
#print axioms SeparatedIndicators.Obstacle.two_sources
#print axioms SeparatedIndicators.Obstacle.width_stability
#print axioms SeparatedIndicators.Obstacle.pin_derivative
#print axioms SeparatedIndicators.Obstacle.action_minimum
#print axioms SeparatedIndicators.Obstacle.flat_minimum
#print axioms SeparatedIndicators.Obstacle.flat_value
#print axioms SeparatedIndicators.Obstacle.short_minimum
#print axioms SeparatedIndicators.Obstacle.long_minimum
#print axioms SeparatedIndicators.Obstacle.complete_minimum
