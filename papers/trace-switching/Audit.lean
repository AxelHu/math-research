import TraceSwitching
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/trace-switching/Audit.lean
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
    if (`TraceSwitching).isPrefixOf mod then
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
  unless m == 10 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms TraceSwitching.absv
#print axioms TraceSwitching.nonnegative
#print axioms TraceSwitching.mismatch
#print axioms TraceSwitching.total
#print axioms TraceSwitching.cheap
#print axioms TraceSwitching.units
#print axioms TraceSwitching.sign
#print axioms TraceSwitching.balanced
#print axioms TraceSwitching.local_rule
#print axioms TraceSwitching.tariff
#print axioms TraceSwitching.restriction
#print axioms TraceSwitching.even_blocks
#print axioms TraceSwitching.even_adjacent
#print axioms TraceSwitching.digit
#print axioms TraceSwitching.gap
#print axioms TraceSwitching.width
#print axioms TraceSwitching.four
#print axioms TraceSwitching.minimal
#print axioms TraceSwitching.odd_gap
#print axioms TraceSwitching.pure
#print axioms TraceSwitching.permanent
#print axioms TraceSwitching.adjacent
#print axioms TraceSwitching.pair
#print axioms TraceSwitching.norm_test
#print axioms TraceSwitching.last_field
#print axioms TraceSwitching.kernel
#print axioms TraceSwitching.both_signs
#print axioms TraceSwitching.run_end
#print axioms TraceSwitching.isolated
#print axioms TraceSwitching.tie_five
#print axioms TraceSwitching.alternative
#print axioms TraceSwitching.missing
#print axioms TraceSwitching.tied_coefficient
#print axioms TraceSwitching.ternary_digit
#print axioms TraceSwitching.Linearized.unique_coordinates
#print axioms TraceSwitching.Linearized.trace_expand
#print axioms TraceSwitching.Linearized.missing_trace_power
#print axioms TraceSwitching.RootGap.cyclic_missing_lower
#print axioms TraceSwitching.RootGap.trace_missing_lower
#print axioms TraceSwitching.SwitchCorollary.classified
#print axioms TraceSwitching.SwitchCorollary.equivalent_output
