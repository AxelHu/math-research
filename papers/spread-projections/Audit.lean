import SpreadProjections
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/spread-projections/Audit.lean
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
    if (`SpreadProjections).isPrefixOf mod then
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
  unless m == 24 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms SpreadProjections.Tilt.local_integral
#print axioms SpreadProjections.Tilt.power_bound
#print axioms SpreadProjections.Tilt.evaluate_power
#print axioms SpreadProjections.exponent_pos
#print axioms SpreadProjections.Tilt.independent_bound
#print axioms SpreadProjections.Tilt.terminal_bound
#print axioms SpreadProjections.Tilt.combined
#print axioms SpreadProjections.Tilt.budget
#print axioms SpreadProjections.Tilt.instability_sum
#print axioms SpreadProjections.Tilt.density_telescope
#print axioms SpreadProjections.Tilt.weight_total
#print axioms SpreadProjections.ReverseTree.accounting
#print axioms SpreadProjections.ReverseTree.witness_bill
#print axioms SpreadProjections.ReverseTree.all_depths
#print axioms SpreadProjections.Law.chain_rule
#print axioms SpreadProjections.Law.data_processing
#print axioms SpreadProjections.Law.pinsker
#print axioms SpreadProjections.Law.child_test
