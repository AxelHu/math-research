import ChainDynamics
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/chain-dynamics/Audit.lean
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
    if (`ChainDynamics).isPrefixOf mod then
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
  unless m == 38 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms AnalyticSpectrum.Uncross.Dimension.measurable_diagonal
#print axioms AnalyticSpectrum.Uncross.Dimension.total_motion
#print axioms AnalyticSpectrum.Uncross.Dimension.variation_limit
#print axioms AnalyticSpectrum.Uncross.Dimension.submodular_lower_bound
#print axioms AnalyticSpectrum.Uncross.ChainLimit.improves_integrable
#print axioms AnalyticSpectrum.Uncross.ChainLimit.improves_finite
#print axioms AnalyticSpectrum.Uncross.Profile.dynamic_short_flag
#print axioms AnalyticSpectrum.Uncross.Dimension.chain_distance
#print axioms AnalyticSpectrum.Uncross.Dimension.nearest_tv
#print axioms AnalyticSpectrum.Uncross.Dimension.chain_potential
#print axioms AnalyticSpectrum.Uncross.Dimension.remaining_le_chain
#print axioms AnalyticSpectrum.Uncross.Dimension.remaining_square
#print axioms AnalyticSpectrum.Uncross.Dimension.remaining_rate
#print axioms AnalyticSpectrum.Uncross.ChainLimit.event_rate
#print axioms AnalyticSpectrum.Uncross.ChainLimit.integral_rate
#print axioms AnalyticSpectrum.Uncross.Operations.crossing_antitone
#print axioms AnalyticSpectrum.Uncross.Dimension.crossing_rate
#print axioms AnalyticSpectrum.Uncross.Dimension.interval_witness
#print axioms AnalyticSpectrum.Uncross.ChainLimit.tail_witness
#print axioms AnalyticSpectrum.Uncross.Dimension.segment_variation
#print axioms AnalyticSpectrum.Uncross.ChainLimit.tail_variation
#print axioms AnalyticSpectrum.Uncross.ChainLimit.certified
#print axioms AnalyticSpectrum.Uncross.ChainLimit.nearest_comparison
#print axioms AnalyticSpectrum.Uncross.ChainLimit.rank_two
#print axioms AnalyticSpectrum.Uncross.Dimension.quantitative_uncrossing
#print axioms AnalyticSpectrum.Uncross.Diamond.recurrence
#print axioms AnalyticSpectrum.Uncross.Diamond.chain_exact
#print axioms AnalyticSpectrum.Uncross.Diamond.sharp_orbit
#print axioms AnalyticSpectrum.Uncross.Diamond.sharp_variation
#print axioms AnalyticSpectrum.Uncross.tv_balance
#print axioms AnalyticSpectrum.Uncross.tv_integral
#print axioms AnalyticSpectrum.Uncross.Dimension.RankTest.bound_all
#print axioms AnalyticSpectrum.Uncross.Dimension.RankTest.pair_right
#print axioms AnalyticSpectrum.Uncross.Dimension.rankDistance_le_tv
#print axioms AnalyticSpectrum.Uncross.Dimension.tv_le_rankDistance
#print axioms AnalyticSpectrum.Uncross.Dimension.rankDistance_step
#print axioms AnalyticSpectrum.Uncross.Dimension.tv_iterate
#print axioms AnalyticSpectrum.Uncross.Dimension.retract_fixed
#print axioms AnalyticSpectrum.Uncross.Dimension.retract_idempotent
#print axioms AnalyticSpectrum.Uncross.Dimension.rankDistance_retract
#print axioms AnalyticSpectrum.Uncross.Dimension.tv_retract
#print axioms AnalyticSpectrum.Uncross.Dimension.nearest_selector
#print axioms AnalyticSpectrum.Uncross.Dimension.chain_transport
#print axioms AnalyticSpectrum.Uncross.Dimension.optimal_comparison
#print axioms AnalyticSpectrum.Uncross.Boolean.decreasing_digits
#print axioms AnalyticSpectrum.Uncross.Boolean.invariant
#print axioms AnalyticSpectrum.Uncross.Boolean.output_initial
#print axioms AnalyticSpectrum.Uncross.Boolean.sharp_lipschitz
#print axioms AnalyticSpectrum.Uncross.Boolean.sharp_comparison
