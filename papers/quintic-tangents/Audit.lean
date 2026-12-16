import QuinticTangents
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/quintic-tangents/Audit.lean
Only QuinticTangents and its submodules are local in this closure.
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
  let mut own := 0
  let mut ownTs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`QuinticTangents).isPrefixOf mod then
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
      if (`QuinticTangents).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 6 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms QuinticTangents.no_low_relation
#print axioms QuinticTangents.mixed_line
#print axioms QuinticTangents.quartic
#print axioms QuinticTangents.line_det
#print axioms QuinticTangents.polar
#print axioms QuinticTangents.power_three
#print axioms QuinticTangents.power_five
#print axioms QuinticTangents.translate_two
#print axioms QuinticTangents.translate_three
#print axioms QuinticTangents.all_equal
#print axioms QuinticTangents.two_support
#print axioms QuinticTangents.two_pairing
#print axioms QuinticTangents.projected
#print axioms QuinticTangents.through_order
#print axioms QuinticTangents.obstruction_rank
#print axioms QuinticTangents.split_polar
#print axioms QuinticTangents.cross_equal
#print axioms QuinticTangents.column_cost
#print axioms QuinticTangents.force_divisor
#print axioms QuinticTangents.parity_cost
#print axioms QuinticTangents.cross_cut
#print axioms QuinticTangents.small_column
#print axioms QuinticTangents.ordinary_case
#print axioms QuinticTangents.four_cut
#print axioms QuinticTangents.common_zero
#print axioms QuinticTangents.four_case
#print axioms QuinticTangents.two_cut
#print axioms QuinticTangents.two_case
#print axioms QuinticTangents.degree_bound
