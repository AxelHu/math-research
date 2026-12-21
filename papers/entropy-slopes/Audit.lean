import EntropySlopes
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/entropy-slopes/Audit.lean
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
    if (`EntropySlopes).isPrefixOf mod then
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
  unless m == 35 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms EntropySlopes.noisier_gain
#print axioms EntropySlopes.NoiseCurve.drift
#print axioms EntropySlopes.NoiseCurve.integer_near
#print axioms EntropySlopes.NoiseCurve.round_mean
#print axioms EntropySlopes.NoiseCurve.variation_bound
#print axioms EntropySlopes.NoiseCurve.approximates
#print axioms EntropySlopes.Approximation.count
#print axioms EntropySlopes.Approximation.visit_sum
#print axioms EntropySlopes.pack_earlier
#print axioms EntropySlopes.Graph.typical_column
#print axioms EntropySlopes.Graph.triple_count
#print axioms EntropySlopes.Graph.difference_bound
#print axioms EntropySlopes.extract_differences
#print axioms EntropySlopes.energy_mixed
#print axioms EntropySlopes.root_add
#print axioms EntropySlopes.energy_remainder
#print axioms EntropySlopes.extract_piece
#print axioms EntropySlopes.energy_pack
#print axioms EntropySlopes.dyad_carries
#print axioms EntropySlopes.Carries.cover_transfer
#print axioms EntropySlopes.labelEntropy_of_differences
#print axioms EntropySlopes.Piece.earlier
#print axioms EntropySlopes.group_count
#print axioms EntropySlopes.dyadic_weak_third
#print axioms EntropySlopes.signal_carries
#print axioms EntropySlopes.HasNoiseData.profile
#print axioms EntropySlopes.HasNoiseData.weak_third
#print axioms EntropySlopes.sum_of_weak_third
#print axioms EntropySlopes.HasNoiseData.energy_sum
#print axioms EntropySlopes.Observation.push_eq
#print axioms EntropySlopes.Observation.weak_third
#print axioms EntropySlopes.Observation.endpoint
#print axioms EntropySlopes.sum_law
#print axioms EntropySlopes.displacement_le
#print axioms EntropySlopes.four_floors
#print axioms EntropySlopes.Observation.near_bound
#print axioms EntropySlopes.kernel_le
#print axioms EntropySlopes.integral_kernel
#print axioms EntropySlopes.Observation.near_summable
#print axioms EntropySlopes.Observation.riesz
