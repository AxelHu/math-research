import QuinticCoefficient
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/quintic-coefficient/Audit.lean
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
    if (`QuinticCoefficient).isPrefixOf mod then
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
  unless m == 5 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms QuinticCoefficient.zeros
#print axioms QuinticCoefficient.rank_one
#print axioms QuinticCoefficient.total
#print axioms QuinticCoefficient.full
#print axioms QuinticCoefficient.missing
#print axioms QuinticCoefficient.comparison
#print axioms QuinticCoefficient.full_place
#print axioms QuinticCoefficient.missing_place
#print axioms QuinticCoefficient.certificate
#print axioms QuinticCoefficient.initial
#print axioms QuinticCoefficient.paired
#print axioms QuinticCoefficient.single
#print axioms QuinticCoefficient.low
#print axioms QuinticCoefficient.high_precision
#print axioms QuinticCoefficient.high_full
#print axioms QuinticCoefficient.high_paired
#print axioms QuinticCoefficient.high_missing
#print axioms QuinticCoefficient.polarization
#print axioms QuinticCoefficient.contracted
#print axioms QuinticCoefficient.sq
#print axioms QuinticCoefficient.sixteenth
#print axioms QuinticCoefficient.double_first
#print axioms QuinticCoefficient.double_second
