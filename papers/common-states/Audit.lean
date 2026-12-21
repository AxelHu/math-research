import CommonStates
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/common-states/Audit.lean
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
    if (`CommonStates).isPrefixOf mod then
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
  unless m == 40 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms CommonStates.Joint.dichotomy
#print axioms CommonStates.Joint.from_partial
#print axioms CommonStates.Joint.restore
#print axioms CommonStates.Process.from_gap
#print axioms CommonStates.Process.after_edits
#print axioms CommonStates.Process.edit_iff
#print axioms CommonStates.Process.edited_state
#print axioms CommonStates.Readout.state_moment
#print axioms CommonStates.Readout.state_square
#print axioms CommonStates.Readout.state_sup
#print axioms CommonStates.Readout.infinite_tail
#print axioms CommonStates.Joint.from_product
#print axioms CommonStates.Readout.greatest_factors
#print axioms CommonStates.Readout.commonEvent_iff
#print axioms CommonStates.Readout.constant_on_state
#print axioms CommonStates.Readout.induced
#print axioms CommonStates.Readout.tail_decomposition
#print axioms CommonStates.Experiment.count_le_rnDeriv_moment
#print axioms CommonStates.Experiment.count_le_rnDeriv_square
#print axioms CommonStates.Density.energy_eq_iff_conditionals
#print axioms CommonStates.Density.sharp_statistics
#print axioms CommonStates.Density.moment_eq_iff_diagonal_uniform
#print axioms CommonStates.Density.essSup_eq_iff_diagonal_uniform
#print axioms CommonStates.Copy.example_threshold
#print axioms CommonStates.Joint.count_from_tail
#print axioms CommonStates.Density.frequent_large_tail
#print axioms CommonStates.Joint.count_from_centered
#print axioms CommonStates.Density.one_fifth_of_distinct
#print axioms CommonStates.Readout.trivial_below_fifth
