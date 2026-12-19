import MovingExceptions
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/moving-exceptions/Audit.lean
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
    if (`MovingExceptions).isPrefixOf mod then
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
  unless m == 106 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms MovingExceptions.adaptive_incidence
#print axioms MovingExceptions.analytic_constants
#print axioms MovingExceptions.pairing_bound
#print axioms MovingExceptions.moving_row_estimate
#print axioms MovingExceptions.polynomial_price
#print axioms MovingExceptions.faithful_plane
#print axioms MovingExceptions.tensor_dimension
#print axioms MovingExceptions.analytic_rank
#print axioms MovingExceptions.tensor_jet
#print axioms MovingExceptions.tensor_price
#print axioms MovingExceptions.coordinate_dimension
#print axioms MovingExceptions.intrinsic_price
#print axioms MovingExceptions.two_profile
#print axioms MovingExceptions.FourVariables.charge_eleven
#print axioms MovingExceptions.FourVariables.quotient_cost
#print axioms MovingExceptions.FourVariables.eleven
#print axioms MovingExceptions.FourVariables.chart_dimension
#print axioms MovingExceptions.FourVariables.null_exception_dimension
#print axioms MovingExceptions.Pins.dimH_anchors
#print axioms MovingExceptions.Pins.individual_pins
#print axioms MovingExceptions.threshold_loss
#print axioms MovingExceptions.budget_endpoint
#print axioms MovingExceptions.rank_budget_codimension
#print axioms MovingExceptions.FourCosts.all_rank_costs
#print axioms MovingExceptions.Fixed.one_combination
#print axioms MovingExceptions.Fixed.all_combinations
#print axioms MovingExceptions.Fixed.Quadratic.polynomial_basis
#print axioms MovingExceptions.Fixed.Quadratic.quadratic_ten
#print axioms MovingExceptions.ThreeRows.counts_table
#print axioms MovingExceptions.Quadratics.independent
#print axioms MovingExceptions.ThreeRows.basis
#print axioms MovingExceptions.ThreeRows.factors
#print axioms MovingExceptions.ThreeRows.thirty_two
#print axioms MovingExceptions.Generator.generator_ends
#print axioms MovingExceptions.Generator.codimension
#print axioms MovingExceptions.Strips.cover
#print axioms MovingExceptions.Strips.incidence
#print axioms MovingExceptions.history_bound
#print axioms MovingExceptions.Strips.fractional_integral
#print axioms MovingExceptions.Strips.dyadic
#print axioms MovingExceptions.Strips.bad_weight
#print axioms MovingExceptions.Strips.minor_witness
#print axioms MovingExceptions.Strips.moving_weight
#print axioms MovingExceptions.Strips.pullback_ball
#print axioms MovingExceptions.Strips.continuation_strip
#print axioms MovingExceptions.Strips.ball_weight
