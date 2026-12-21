import GaussianPins
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/gaussian-pins/Audit.lean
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
    if (`GaussianPins).isPrefixOf mod then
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
  unless m == 60 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms GaussianPins.System.normalized
#print axioms GaussianPins.System.null_projection
#print axioms GaussianPins.System.singular_projection
#print axioms GaussianPins.System.intervals
#print axioms GaussianPins.null_example
#print axioms GaussianPins.twin_examples

#print axioms GaussianPins.DarkDimensions.rational_dimensions
#print axioms GaussianPins.DarkDimensions.dense_null_dimensions

#print axioms GaussianPins.Thin.matched_dense_dimensions

/-! Prescribed sizes and rational dimensions. -/
#print axioms GaussianPins.System.singular_of_moment
#print axioms GaussianPins.System.moment_of_factors
#print axioms ExactPins.center_half
#print axioms ExactPins.majority
#print axioms ExactPins.layout_gap
#print axioms ExactPins.Plan.spaced
#print axioms ExactPins.Plan.net
#print axioms ExactPins.Plan.factors
#print axioms ExactPins.Plan.singular
#print axioms ExactPins.Plan.interval
#print axioms ExactPins.common_residual
#print axioms ExactPins.Plan.matched
#print axioms ExactPins.consecutive
#print axioms ExactPins.common_interval
#print axioms ExactPins.matched_rational_dimensions

/-! A single replacement of a translation. -/
#print axioms OnePin.zero_gdelta
#print axioms OnePin.empty_gdelta
#print axioms OnePin.length_dichotomy
#print axioms OnePin.interval_dichotomy
#print axioms OnePin.Family.exchange
#print axioms OnePin.Family.spaced
#print axioms OnePin.Family.singular
#print axioms OnePin.residual
#print axioms OnePin.Family.switches
#print axioms OnePin.exact_size_switches
#print axioms OnePin.rational_switches

/-! Critical Hausdorff measure on the fibres. -/
#print axioms FibreCost.almost_cover
#print axioms FibreCost.charge_integral
#print axioms FibreCost.lower_fibre
#print axioms FibreCost.majorant
#print axioms FibreCost.null_slices
#print axioms FibreCost.singular_slices
#print axioms FibreCost.real_slices
#print axioms FibreCost.critical_projection
#print axioms FibreCost.lift_switch
#print axioms FibreCost.interval_pair
#print axioms FibreCost.rational_intervals

/-! The common set of directions, uniform interval widths and critical slices. -/
#print axioms ExactPins.window_nonempty
#print axioms ExactPins.window_53
#print axioms ExactPins.scaled_window
#print axioms ExactPins.uniform_window
#print axioms FibreCost.singular_of_null_image
#print axioms FibreCost.uniform_pair
#print axioms FibreCost.prescribed
#print axioms FibreCost.at_scale
#print axioms FibreCost.exact_all_pairs
#print axioms FibreCost.rational_all_pairs
