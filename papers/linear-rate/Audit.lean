import LinearRate
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/linear-rate/Audit.lean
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
    if (`LinearRate).isPrefixOf mod then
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
  unless m == 61 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms LinearRate.midpoint_square
#print axioms LinearRate.charge_energy
#print axioms LinearRate.two_replacements
#print axioms LinearRate.local_cost_bound
#print axioms LinearRate.contraction
#print axioms LinearRate.uniform_crossing
#print axioms LinearRate.uniform_tail
#print axioms LinearRate.uniform_corrected_tail
#print axioms LinearRate.uniform_square_tail
#print axioms LinearRate.Strip.middle_step
#print axioms LinearRate.Strip.potential_exact
#print axioms LinearRate.Strip.sharp_order
#print axioms LinearRate.weighted_step
#print axioms LinearRate.endpoint_finite
#print axioms LinearRate.effective_formula
#print axioms LinearRate.weighted_support
#print axioms LinearRate.finite_charge_tangent
#print axioms LinearRate.small_contraction
#print axioms LinearRate.complementary_cost
#print axioms LinearRate.both_lines
#print axioms LinearRate.affine_bounds
#print axioms LinearRate.risk_three
#print axioms LinearRate.risk_four
#print axioms LinearRate.risk_five
#print axioms LinearRate.potential_internal
#print axioms LinearRate.internal_loss
#print axioms LinearRate.regular_contraction
#print axioms LinearRate.rank_two_small
#print axioms LinearRate.full_contraction
#print axioms LinearRate.full_shift
#print axioms LinearRate.full_current
#print axioms LinearRate.full_crossing
#print axioms LinearRate.precise_round
#print axioms LinearRate.precise_cutoff
#print axioms LinearRate.full_tail
#print axioms LinearRate.full_current_sum
#print axioms LinearRate.full_current_cutoff
#print axioms LinearRate.full_corrected_tail
#print axioms LinearRate.full_square_tail
#print axioms LinearRate.vanishing
#print axioms LinearRate.full_scaled
#print axioms LinearRate.full_limsup

#print axioms LinearRate.Strip.active_mass
#print axioms LinearRate.Strip.distance_between
#print axioms LinearRate.Strip.distance_step
#print axioms LinearRate.Strip.distance_limit
#print axioms LinearRate.RankTwo.data
#print axioms LinearRate.RankTwo.internal_neighbors
#print axioms LinearRate.RankTwo.degree_eq
#print axioms LinearRate.RankTwo.diagonal_bound
#print axioms LinearRate.RankTwo.pair_lower
#print axioms LinearRate.RankTwo.prob_internal
#print axioms LinearRate.RankTwo.density
#print axioms LinearRate.RankTwo.point_step
#print axioms LinearRate.RankTwo.internal_step
#print axioms LinearRate.RankTwo.degree_step
#print axioms LinearRate.RankTwo.prob_step
#print axioms LinearRate.RankTwo.scalar
#print axioms LinearRate.RankTwo.pair_bound
#print axioms LinearRate.RankTwo.step_lift
#print axioms LinearRate.RankTwo.sharp_step
#print axioms LinearRate.RankTwo.step_necessary
#print axioms LinearRate.RankTwo.twins_prob
#print axioms LinearRate.RankTwo.twins_step
#print axioms LinearRate.RankTwo.step_equality
#print axioms LinearRate.RankTwo.root_step
#print axioms LinearRate.RankTwo.root_step_eq
#print axioms LinearRate.RankTwo.sharp_tail
#print axioms LinearRate.RankTwo.sharp_square
#print axioms LinearRate.RankTwo.twins_persist
#print axioms LinearRate.RankTwo.tail_equality
#print axioms LinearRate.RankTwo.square_equality
#print axioms LinearRate.RankTwo.internal_between
#print axioms LinearRate.RankTwo.distance_between
#print axioms LinearRate.RankTwo.internal_limit
#print axioms LinearRate.RankTwo.distance_limit
#print axioms LinearRate.RankTwo.tail_internal
#print axioms LinearRate.RankTwo.point_step_zero
#print axioms LinearRate.RankTwo.point_step_eq
#print axioms LinearRate.RankTwo.prob_floor
#print axioms LinearRate.RankTwo.prob_full_zero
#print axioms LinearRate.RankTwo.complement_mass
#print axioms LinearRate.RankTwo.pair_step_back
#print axioms LinearRate.RankTwo.atomic_pair_step
#print axioms LinearRate.RankTwo.zero_forward
#print axioms LinearRate.RankTwo.zero_open
#print axioms LinearRate.RankTwo.extremal_forward
#print axioms LinearRate.RankTwo.extremal_open
#print axioms LinearRate.RankTwo.extremal_full
#print axioms LinearRate.RankTwo.extremal_next
#print axioms LinearRate.RankTwo.after_first
#print axioms LinearRate.RankTwo.extremal_iterate
#print axioms LinearRate.RankTwo.sharp_time
#print axioms LinearRate.RankTwo.sharp_time_equality
#print axioms LinearRate.RankTwo.future_equality
#print axioms LinearRate.RankTwo.future_zero
#print axioms LinearRate.RankTwo.halfOrbit_bounds
#print axioms LinearRate.RankTwo.halfOrbit_step
#print axioms LinearRate.RankTwo.advance_max
#print axioms LinearRate.RankTwo.advance_strict
#print axioms LinearRate.RankTwo.radius_nonneg
#print axioms LinearRate.RankTwo.radius_sq
#print axioms LinearRate.RankTwo.full_pair_iff
#print axioms LinearRate.RankTwo.radius_step
#print axioms LinearRate.RankTwo.radius_first
#print axioms LinearRate.RankTwo.full_pair_persists
#print axioms LinearRate.RankTwo.radius_envelope
#print axioms LinearRate.RankTwo.crossing_envelope
#print axioms LinearRate.RankTwo.tail_envelope
#print axioms LinearRate.RankTwo.tv_between
#print axioms LinearRate.RankTwo.tv_limit
#print axioms LinearRate.RankTwo.window_envelope
#print axioms LinearRate.RankTwo.full_pair_exists
#print axioms LinearRate.RankTwo.simultaneous_envelopes
#print axioms LinearRate.RankTwo.omitted_mass
#print axioms LinearRate.RankTwo.entire_support
#print axioms LinearRate.RankTwo.supported_step
#print axioms LinearRate.RankTwo.supported_iterate
#print axioms LinearRate.RankTwo.finite_diagonal
#print axioms LinearRate.RankTwo.finite_variance
#print axioms LinearRate.RankTwo.flatRatio_bounds
#print axioms LinearRate.RankTwo.leastMass_step
#print axioms LinearRate.RankTwo.leastMass_bound
#print axioms LinearRate.RankTwo.leastMass_compare
#print axioms LinearRate.RankTwo.finite_crossing
#print axioms LinearRate.RankTwo.initial_crossing
#print axioms LinearRate.RankTwo.flat_evolution
#print axioms LinearRate.RankTwo.initial_loss
#print axioms LinearRate.RankTwo.initial_window
#print axioms LinearRate.RankTwo.flat_exists
#print axioms LinearRate.RankTwo.point_iterate_zero
#print axioms LinearRate.RankTwo.full_dust_crossing
#print axioms LinearRate.RankTwo.initial_interval
#print axioms LinearRate.RankTwo.initial_interval_bounds
#print axioms LinearRate.RankTwo.initial_unit
#print axioms LinearRate.RankTwo.infinite_approximation
#print axioms LinearRate.RankTwo.initial_tail
#print axioms LinearRate.RankTwo.tail_maximum
#print axioms LinearRate.RankTwo.finite_initial_maxima
#print axioms LinearRate.RankTwo.infinite_initial_suprema
