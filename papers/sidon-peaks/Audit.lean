import SidonPeaks
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sidon-peaks/Audit.lean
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
    if (`SidonPeaks).isPrefixOf mod then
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

#print axioms SidonPeaks.affine_unique
#print axioms SidonPeaks.affine_sidon
#print axioms SidonPeaks.cubic_tag
#print axioms SidonPeaks.through_minpoly
#print axioms SidonPeaks.evaluation_product
#print axioms SidonPeaks.quadratic_sidon
#print axioms SidonPeaks.chord_normalize
#print axioms SidonPeaks.ban_point
#print axioms SidonPeaks.deletion_bound
#print axioms SidonPeaks.recover
#print axioms SidonPeaks.suffix
#print axioms SidonPeaks.window
#print axioms SidonPeaks.residual_indices
#print axioms SidonPeaks.chord_exclusion

#print axioms SidonPeaks.FieldTower.fixed_mono
#print axioms SidonPeaks.FieldTower.inf_fixed
#print axioms SidonPeaks.FieldTower.card_fixed
#print axioms SidonPeaks.FieldTower.stage
#print axioms SidonPeaks.FieldTower.alternating_chain
#print axioms SidonPeaks.FieldTower.exists_degree_in_prime_stage

#print axioms SidonPeaks.Glue.sidon_union
#print axioms SidonPeaks.EvenLayer.sidon_labels
#print axioms SidonPeaks.EvenLayer.tower_even_layer
