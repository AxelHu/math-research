import PeakCoeff
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/peak-coeff/Audit.lean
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
    if (`PeakCoeff).isPrefixOf mod then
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
  unless m == 118 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms PeakCoeff.isolate
#print axioms PeakCoeff.persistent
#print axioms PeakCoeff.peak_or_initial
#print axioms PeakCoeff.max_growth
#print axioms PeakCoeff.band_iteration
#print axioms PeakCoeff.periodic_rate
#print axioms PeakCoeff.ternary_optimum_limit
#print axioms PeakCoeff.contraction_barrier
#print axioms PeakCoeff.restricted_word_bound
#print axioms PeakCoeff.cosine_expansion
#print axioms PeakCoeff.two_step_strict
#print axioms PeakCoeff.block_integral_spectrum
#print axioms PeakCoeff.block_integral_strict
#print axioms PeakCoeff.tripling_pressure_exists
#print axioms PeakCoeff.strict_phase_separation
#print axioms PeakCoeff.cantor_wave_laws

#print axioms PeakLink.ClockSemigroup.saturate
#print axioms PeakLink.exists_presentation
#print axioms PeakLink.Presentation.corrected
#print axioms PeakLink.Presentation.universal_peak
#print axioms PeakLink.Presentation.peaks_separated
#print axioms PeakLink.Presentation.absolute
#print axioms PeakLink.Presentation.extract
#print axioms PeakLink.Presentation.word_gap
#print axioms PeakLink.Presentation.ambient_iff
#print axioms PeakLink.Presentation.step_independent
#print axioms PeakLink.Presentation.slice_count
#print axioms PeakLink.Presentation.slice_even
#print axioms PeakLink.Presentation.log_span
#print axioms PeakLink.Presentation.lag_geometric
#print axioms PeakLink.Presentation.central
#print axioms PeakLink.Presentation.offset_estimate
#print axioms PeakLink.Presentation.periodic_center
#print axioms PeakLink.Presentation.gauge_conj
#print axioms PeakLink.Presentation.prefix_bound
#print axioms PeakLink.Presentation.uniform_shift
#print axioms PeakLink.actual_localization

#print axioms PeakDigits.Law.step
#print axioms PeakDigits.Law.height_pos
#print axioms PeakDigits.Law.height_strict
#print axioms PeakDigits.Law.height
#print axioms PeakDigits.Law.primitive
#print axioms PeakDigits.Law.integer_maximizers
#print axioms PeakDigits.Law.rational_orbit
#print axioms PeakDigits.Law.orbit_iff
#print axioms PeakDigits.Law.shell_gap
#print axioms PeakDigits.Law.peak_iff
#print axioms PeakDigits.Law.two_representatives
#print axioms PeakDigits.Law.count
#print axioms PeakDigits.Law.half_phase
#print axioms PeakDigits.Law.half_paperPhase
#print axioms PeakDigits.Law.wave_pair
#print axioms PeakDigits.Law.cantor
#print axioms PeakDigits.Law.digit_endpoint
#print axioms PeakDigits.certified_near
#print axioms PeakDigits.cost_bound
#print axioms PeakDigits.periodic_optimum
#print axioms PeakDigits.locked
#print axioms PeakDigits.open_lock
#print axioms PeakDigits.alternating_invariant
#print axioms PeakDigits.invariant_bound
#print axioms PeakDigits.unique_maximum

#print axioms PeakWindow.average_limit
#print axioms PeakWindow.pair_bounds
#print axioms PeakWindow.angle_range
#print axioms PeakWindow.switch_difference
#print axioms PeakWindow.threshold_match
#print axioms PeakWindow.endpoint_branch
#print axioms PeakWindow.Branch.exterior
#print axioms PeakWindow.Branch.maximum
#print axioms PeakWindow.odd_cycle
#print axioms PeakWindow.deficit_limit
#print axioms PeakWindow.beyond
#print axioms PeakWindow.exact_interval
#print axioms PeakWindow.two_cycle_limit
#print axioms PeakWindow.arc_rigidity
#print axioms PeakWindow.closed_maximum
#print axioms PeakWindow.sharp_window
#print axioms PeakWindow.A_scale
#print axioms PeakWindow.B_scale
#print axioms PeakWindow.width_asymptotic

#print axioms PeakEscape.unshifted
#print axioms PeakEscape.negative_step
#print axioms PeakEscape.positive_step
#print axioms PeakEscape.block_sum
#print axioms PeakEscape.Walk.append
#print axioms PeakEscape.Walk.closed
#print axioms PeakEscape.pure_average
#print axioms PeakEscape.mixed_average
#print axioms PeakEscape.steep
#print axioms PeakEscape.spacing_ratio
#print axioms PeakEscape.at_crossing
#print axioms PeakEscape.mixed_crossings
#print axioms PeakEscape.potential_step
#print axioms PeakEscape.pin_closes
#print axioms PeakEscape.changed_cycle
#print axioms PeakEscape.insertion_limit
#print axioms PeakEscape.improvement
#print axioms PeakEscape.necessary
