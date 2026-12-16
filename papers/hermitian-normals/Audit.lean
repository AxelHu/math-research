import HermitianNormals
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/hermitian-normals/Audit.lean
The local closure includes two modules from QuinticTangents.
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
    if (`HermitianNormals).isPrefixOf mod || (`QuinticTangents).isPrefixOf mod then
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
      if (`HermitianNormals).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 8 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms HermitianNormals.rank_one
#print axioms HermitianNormals.product_minor
#print axioms HermitianNormals.normal
#print axioms HermitianNormals.terminal
#print axioms HermitianNormals.frob16
#print axioms HermitianNormals.orthog
#print axioms HermitianNormals.contact
#print axioms HermitianNormals.tangent_pencil
#print axioms HermitianNormals.psi_factor
#print axioms HermitianNormals.inverse_three
#print axioms HermitianNormals.inverse_four
#print axioms HermitianNormals.frame_pairing
#print axioms HermitianNormals.ninth_minor
#print axioms HermitianNormals.ninth_polar
#print axioms HermitianNormals.lift_to_order
#print axioms HermitianNormals.correct
#print axioms HermitianNormals.one_row
#print axioms HermitianNormals.interpolate
#print axioms HermitianNormals.window
#print axioms HermitianNormals.multiplier
#print axioms HermitianNormals.joint
#print axioms HermitianNormals.scaled
#print axioms HermitianNormals.final_ratio
#print axioms HermitianNormals.final_exclusion
