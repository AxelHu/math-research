import ExteriorLifting
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/exterior-lifting/Audit.lean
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
    if (`ExteriorLifting).isPrefixOf mod then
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
  unless m == 11 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms ExteriorLifting.Rows.split
#print axioms ExteriorLifting.Rows.variation_exact
#print axioms ExteriorLifting.GradedSeries.product_zero
#print axioms ExteriorLifting.Product.transport
#print axioms ExteriorLifting.Product.defect
#print axioms ExteriorLifting.Product.correction
#print axioms ExteriorLifting.Approximation.extend
#print axioms ExteriorLifting.Approximation.factorization
#print axioms ExteriorLifting.reciprocal
#print axioms ExteriorLifting.shift
#print axioms ExteriorLifting.compose_on
#print axioms ExteriorLifting.additive_cocycle
#print axioms ExteriorLifting.corrected_overlap
#print axioms ExteriorLifting.linear_change
#print axioms ExteriorLifting.chart_differential
#print axioms ExteriorLifting.tuple_correction
