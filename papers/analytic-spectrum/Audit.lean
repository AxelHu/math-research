import AnalyticSpectrum
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/analytic-spectrum/Audit.lean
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
    if (`AnalyticSpectrum).isPrefixOf mod then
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
  unless m == 17 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms AnalyticSpectrum.KL_nonneg
#print axioms AnalyticSpectrum.KL_eq_zero_iff
#print axioms AnalyticSpectrum.KL_chain
#print axioms AnalyticSpectrum.KL_cells_le
#print axioms AnalyticSpectrum.KL_cells_eq_iff
#print axioms AnalyticSpectrum.tilt_eq_iff
#print axioms AnalyticSpectrum.variational_gap
#print axioms AnalyticSpectrum.variational_eq_iff
#print axioms AnalyticSpectrum.variational_zero
#print axioms AnalyticSpectrum.variational_unique
#print axioms AnalyticSpectrum.finite_variational
#print axioms AnalyticSpectrum.pressure_max
#print axioms AnalyticSpectrum.renyi_max
#print axioms AnalyticSpectrum.wordMass_append
#print axioms AnalyticSpectrum.duration_append
#print axioms AnalyticSpectrum.prefix_mass_le
#print axioms AnalyticSpectrum.code_cost_bounds
#print axioms AnalyticSpectrum.shannon_overlap_abs
#print axioms AnalyticSpectrum.grid_overlap
#print axioms AnalyticSpectrum.occupied_zero
#print axioms AnalyticSpectrum.occupied_overlap
#print axioms AnalyticSpectrum.coupling_overlap
#print axioms AnalyticSpectrum.flag_step
#print axioms AnalyticSpectrum.LabelFlag.entropy_telescope
#print axioms AnalyticSpectrum.LabelFlag.objective_eq
#print axioms AnalyticSpectrum.LabelFlag.optimizer_valid
#print axioms AnalyticSpectrum.LabelFlag.gibbs_gap
#print axioms AnalyticSpectrum.LabelFlag.stability
#print axioms AnalyticSpectrum.LabelFlag.gibbs_eq_iff
#print axioms AnalyticSpectrum.LabelFlag.nested_gibbs
#print axioms AnalyticSpectrum.LabelFlag.conditional_gibbs
#print axioms AnalyticSpectrum.LabelFlag.zero_independent
