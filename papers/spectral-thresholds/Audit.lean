import SpectralThresholds
import Lean.Util.CollectAxioms

/-! Independent audit for all declarations in the preprint 238 modules,
including generated declarations. Run after building the entry point. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SpectralThresholds).isPrefixOf mod then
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
  unless modules == 35 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms SpectralThresholds.chord_step
#print axioms SpectralThresholds.displacement_bound
#print axioms SpectralThresholds.return_bound
#print axioms SpectralThresholds.dyadic_gap
#print axioms SpectralThresholds.periodic_of_conditional
#print axioms SpectralThresholds.periodic_of_dyadic_sum
#print axioms SpectralThresholds.periodic_of_summable
#print axioms SpectralThresholds.rational_of_summable
#print axioms SpectralThresholds.summable_atoms
#print axioms SpectralThresholds.rational_of_ergodic
#print axioms SpectralThresholds.ergodic_dyadic_gap
#print axioms SpectralThresholds.finite_prediction
#print axioms SpectralThresholds.rounding_mean
#print axioms SpectralThresholds.rounding_sparse
#print axioms SpectralThresholds.rounding_second
#print axioms SpectralThresholds.innovation_expectation
#print axioms SpectralThresholds.update_bounds
#print axioms SpectralThresholds.weighted_absorption
#print axioms SpectralThresholds.information_tail
#print axioms SpectralThresholds.decoding_moment
#print axioms SpectralThresholds.envelope_all_ranks
#print axioms SpectralThresholds.weighted_drops
#print axioms SpectralThresholds.ordinary_drops
#print axioms SpectralThresholds.critical_cap
#print axioms SpectralThresholds.atomic_caps_diverge
#print axioms SpectralThresholds.small_envelope
#print axioms SpectralThresholds.normalized_witness
#print axioms SpectralThresholds.bernoulli_parameters
