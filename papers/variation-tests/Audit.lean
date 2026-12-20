import VariationTests
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/variation-tests/Audit.lean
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
    if (`VariationTests).isPrefixOf mod then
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
  unless m == 16 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms VariationTests.finite_branch_moment
#print axioms VariationTests.removed_moment
#print axioms VariationTests.BranchBounds.diagonal_gram
#print axioms VariationTests.Reduction.telescope
#print axioms VariationTests.centered_gram
#print axioms VariationTests.short_window
#print axioms VariationTests.exponential_window
#print axioms VariationTests.word_second_moment
#print axioms VariationTests.Refines.charge
#print axioms VariationTests.Refines.predictable
#print axioms VariationTests.Refines.innovation
#print axioms VariationTests.drift_cost
#print axioms VariationTests.block_bound
#print axioms VariationTests.disintegrate
