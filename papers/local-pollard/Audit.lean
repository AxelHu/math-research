import LocalPollard
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/local-pollard/Audit.lean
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
    if (`LocalPollard).isPrefixOf mod then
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
  unless m == 80 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms LocalPollard.weighted_band
#print axioms LocalPollard.two_weights
#print axioms LocalPollard.cost_excess
#print axioms LocalPollard.large_cross
#print axioms LocalPollard.small_cross
#print axioms LocalPollard.quadratic_scale
#print axioms LocalPollard.quadratic
#print axioms LocalPollard.split_identity
#print axioms LocalPollard.shear_bound
#print axioms LocalPollard.trial_separated
#print axioms LocalPollard.trial_optimal
#print axioms LocalPollard.GapAt.step
#print axioms LocalPollard.pollard_inner
#print axioms LocalPollard.pollard
#print axioms LocalPollard.pollard_uniform
#print axioms LocalPollard.pollard_limit
#print axioms LocalPollard.pollard_dilate
#print axioms LocalPollard.pollard_any
#print axioms LocalPollard.pollard_any_uniform
#print axioms LocalPollard.periodic_attain
#print axioms LocalPollard.periodic_attain_inv
#print axioms LocalPollard.drift_attain
#print axioms LocalPollard.drift_loss
#print axioms LocalPollard.tangent_bound
#print axioms LocalPollard.avg_le
#print axioms LocalPollard.Marginals.at_regular
#print axioms LocalPollard.Marginals.sharp_lower
#print axioms LocalPollard.PeriodicScore.arcCost_support
#print axioms LocalPollard.PeriodicScore.layerGap_identity
#print axioms LocalPollard.PeriodicScore.leading_isGreatest
#print axioms LocalPollard.PeriodicScore.shortLeading_isGreatest
#print axioms LocalPollard.PeriodicScore.leading_global
#print axioms LocalPollard.PeriodicScore.shortLeading_global
#print axioms LocalPollard.PeriodicScore.exact_envelope_bounds
#print axioms LocalPollard.PeriodicScore.short_envelope_bounds
#print axioms LocalPollard.PeriodicScore.uniform_errors
#print axioms LocalPollard.PeriodicScore.fixed_in_model
#print axioms LocalPollard.PeriodicScore.fixed_ratio_model
#print axioms LocalPollard.PeriodicScore.fixed_limit
#print axioms LocalPollard.PeriodicScore.fixed_isLeast
#print axioms LocalPollard.PeriodicScore.fixed_isLUB
#print axioms LocalPollard.ArcReal.phase_cost
#print axioms LocalPollard.ArcReal.pulses_triple
#print axioms LocalPollard.ArcReal.tested_iff
#print axioms LocalPollard.ArcReal.exact_realize
#print axioms LocalPollard.ArcReal.short_realize
#print axioms LocalPollard.ArcReal.fixed_sequence
#print axioms LocalPollard.ArcReal.exact_sequence
#print axioms LocalPollard.ArcReal.peak_sequence
#print axioms LocalPollard.MeshWitness.leading_early
#print axioms LocalPollard.MeshWitness.leading_middle
#print axioms LocalPollard.MeshWitness.leading_tail
#print axioms LocalPollard.MeshWitness.leading_late
#print axioms LocalPollard.MeshWitness.witness
#print axioms LocalPollard.MeshWitness.leading_continuous
#print axioms LocalPollard.MeshWitness.leading_minimum
#print axioms LocalPollard.MeshWitness.leading_maximum
#print axioms LocalPollard.MeshWitness.real_witness
#print axioms LocalPollard.MeshWitness.atWindow_witness
#print axioms LocalPollard.MeshWitness.benchmark_liminf
#print axioms LocalPollard.MeshWitness.benchmark_limsup
#print axioms LocalPollard.MeshWitness.optimum_lower
#print axioms LocalPollard.MeshWitness.optimum_liminf
#print axioms LocalPollard.MeshWitness.optimum_limsup
#print axioms LocalPollard.PhaseFold.circle
#print axioms LocalPollard.PhaseFold.fold
#print axioms LocalPollard.PhaseFold.mass_split
#print axioms LocalPollard.PhaseFold.cost_split
#print axioms LocalPollard.PhaseFold.compress
#print axioms LocalPollard.PhaseFold.reduce
#print axioms LocalPollard.PhaseFold.prescribed
#print axioms LocalPollard.PhaseFold.exact_sup
#print axioms LocalPollard.PhaseFold.short_sup
#print axioms LocalPollard.PhaseFold.exact_bounds
#print axioms LocalPollard.PhaseFold.short_bounds
