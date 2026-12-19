import ObservedBands
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/observed-bands/Audit.lean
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
    if (`ObservedBands).isPrefixOf mod then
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
  unless m == 54 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms ObservedBands.chart_deriv
#print axioms ObservedBands.radial_kernel
#print axioms ObservedBands.chart_surjective
#print axioms ObservedBands.no_loss
#print axioms ObservedBands.strips
#print axioms ObservedBands.localized
#print axioms ObservedBands.strip_width
#print axioms ObservedBands.restore
#print axioms ObservedBands.uniform_core
#print axioms ObservedBands.telescope

#print axioms ObservedBands.Visibility.compact_uniform_setIntegral
#print axioms ObservedBands.Visibility.direction_image_measurable
#print axioms ObservedBands.Visibility.uniform_radial_area

#print axioms Visible.sparse_self_similar
#print axioms Visible.mass_one
#print axioms Visible.mean_square
#print axioms Visible.mean_deviation
#print axioms Visible.nearest
#print axioms Visible.approximation
#print axioms Visible.packet_estimate
#print axioms Visible.weighted_estimate
#print axioms Visible.simultaneous
#print axioms Visible.sparse_transfer
#print axioms Visible.sparse_iff
#print axioms Visible.self_similar_tests
#print axioms Visible.power_bound
#print axioms Visible.moving_energy
#print axioms Visible.transverse_cap
#print axioms Visible.combined_decay
#print axioms Visible.bulk
#print axioms Visible.self_similar_bulk

#print axioms ShiftEnergy.collision
#print axioms ShiftEnergy.lowpass_pair
#print axioms ShiftEnergy.pairs_cap
#print axioms ShiftEnergy.pair_constant
#print axioms ShiftEnergy.projection_energy
#print axioms ShiftEnergy.tail_cap
#print axioms ShiftEnergy.tail_energy
#print axioms ShiftEnergy.sample_energy
#print axioms ShiftEnergy.oscillation
#print axioms ShiftEnergy.net_error
#print axioms ShiftEnergy.absorb
#print axioms ShiftEnergy.uniform_shift
#print axioms ShiftEnergy.move_energy
#print axioms ShiftEnergy.shifted_cell
#print axioms ShiftEnergy.move_displacement
#print axioms ShiftEnergy.affine_cell
#print axioms ShiftEnergy.self_similar_affine_bulk
#print axioms ShiftEnergy.integrable_power
#print axioms ShiftEnergy.affine_integral
