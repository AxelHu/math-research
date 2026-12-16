import QuinticScales
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/vertical-quintic/Audit.lean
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
    if (`QuinticScales).isPrefixOf mod then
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
  unless m == 7 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms QuinticScales.square_vanish
#print axioms QuinticScales.fourth_compare
#print axioms QuinticScales.align
#print axioms QuinticScales.weights
#print axioms QuinticScales.common_orders
#print axioms QuinticScales.paired
#print axioms QuinticScales.single_zero
#print axioms QuinticScales.unit_transfer
#print axioms QuinticScales.early_unit
#print axioms QuinticScales.early_nonunit
#print axioms QuinticScales.late_contact
#print axioms QuinticScales.late_nonunit
#print axioms QuinticScales.late_missing
#print axioms QuinticScales.plucker
#print axioms QuinticScales.separate
#print axioms QuinticScales.first_column
#print axioms QuinticScales.common_kernel
#print axioms QuinticScales.sq
#print axioms QuinticScales.contractions
#print axioms QuinticScales.at_one
#print axioms QuinticScales.at_half
#print axioms QuinticScales.binomial_lane
#print axioms QuinticScales.binomial_cutoff
#print axioms QuinticScales.strict_lane
#print axioms QuinticScales.total
#print axioms QuinticScales.primary
#print axioms QuinticScales.full
#print axioms QuinticScales.missing
