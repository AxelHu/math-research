import RealMultipliers
import Lean.Util.CollectAxioms

/-! Collect the axioms of every declaration in all proof modules and the root import. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RealMultipliers).isPrefixOf mod then
      let mut count := 0
      let mut thms := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => thms := thms + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        count := count + 1
      logInfo m!"{mod} has {count} constants and {thms} proof constants"
      modules := modules + 1
      declarations := declarations + count
      proofs := proofs + thms
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 89 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants"
  logInfo m!"Dependencies {audit.axioms}"

#print axioms RealMultipliers.no_critical
#print axioms RealMultipliers.Embeds.unique_fixed
#print axioms RealMultipliers.Embeds.small
#print axioms RealMultipliers.Attracting.chart
#print axioms RealMultipliers.Normalized.real_orbit
#print axioms RealMultipliers.Normalized.affine_or_line
#print axioms RealMultipliers.Normalized.maps_selected
#print axioms RealMultipliers.Chart.regular
#print axioms RealMultipliers.tangent
#print axioms RealMultipliers.Family.real_iff
#print axioms RealMultipliers.Family.finite_curve
#print axioms RealMultipliers.Family.uniform_decay
#print axioms RealMultipliers.Family.distortion
#print axioms RealMultipliers.Family.relative_derivatives
#print axioms RealMultipliers.Chart.preserves_family
#print axioms RealMultipliers.Chart.exterior
#print axioms RealMultipliers.Blocks.Matched.context
#print axioms RealMultipliers.Blocks.Matched.ordinary_and_cyclic
#print axioms RealMultipliers.Blocks.costed_exchange
#print axioms RealMultipliers.Blocks.period_change
#print axioms RealMultipliers.Blocks.aligned_periods
#print axioms RealMultipliers.Blocks.longer_windows
#print axioms RealMultipliers.Family.log_lipschitz
#print axioms RealMultipliers.Family.cyclic_stability
#print axioms RealMultipliers.Family.growth_endpoint
#print axioms RealMultipliers.Family.diameter_of_rate
#print axioms RealMultipliers.Family.peak_attained
#print axioms RealMultipliers.Family.peak_comparison
#print axioms RealMultipliers.Family.critical_rate
#print axioms RealMultipliers.Family.forcing
#print axioms RealMultipliers.Blocks.Swaps.hamming
#print axioms RealMultipliers.Family.necessary
#print axioms RealMultipliers.Discount.Cycle.localized
#print axioms RealMultipliers.Discount.observables
#print axioms RealMultipliers.Family.speeds
#print axioms RealMultipliers.Speeds.weighted_diameter
#print axioms RealMultipliers.Family.exact_peak
#print axioms RealMultipliers.Family.local_critical
#print axioms RealMultipliers.Family.weighted_log
#print axioms RealMultipliers.Family.weighted_forcing
#print axioms RealMultipliers.Family.weighted_necessary
#print axioms RealMultipliers.Keys.padded_certificate
#print axioms RealMultipliers.Keys.leading_sum
#print axioms RealMultipliers.Keys.leading_lower
#print axioms RealMultipliers.Cube.opposite
#print axioms RealMultipliers.Cube.lift_bound
#print axioms RealMultipliers.Cube.uniform_bound
#print axioms RealMultipliers.Example.Parameters.family
#print axioms RealMultipliers.Example.Parameters.peaks
#print axioms RealMultipliers.Example.Parameters.slot_derivative
#print axioms RealMultipliers.Example.Parameters.padded_gain
#print axioms RealMultipliers.Example.Parameters.separation
#print axioms RealMultipliers.Example.sharp_at_every_exponent
#print axioms RealMultipliers.Family.upper_window
#print axioms RealMultipliers.Example.Parameters.window
#print axioms RealMultipliers.Example.Parameters.transpositions
#print axioms RealMultipliers.Example.exact_endpoints
#print axioms RealMultipliers.Family.weighted_window
#print axioms RealMultipliers.WeightedScale.invert
#print axioms RealMultipliers.Family.lower_endpoint
#print axioms RealMultipliers.Example.Slow.cap
#print axioms RealMultipliers.Example.Slow.pair_matched
#print axioms RealMultipliers.Example.Slow.pair_swaps
#print axioms RealMultipliers.Example.Slow.pair_gain
#print axioms RealMultipliers.Example.Slow.realize
#print axioms RealMultipliers.Example.Slow.sharp
#print axioms RealMultipliers.Example.Slow.exact_endpoints
