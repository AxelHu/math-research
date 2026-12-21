import CurvedFibres
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/curved-fibres/Audit.lean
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
    if (`CurvedFibres).isPrefixOf mod then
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
  unless m == 18 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms CurvedFibres.OpenTests.fst_ac
#print axioms CurvedFibres.OpenTests.ae_support_subset
#print axioms CurvedFibres.support_eq_of_openTests
#print axioms CurvedFibres.Cuts.Densities.transfer
#print axioms CurvedFibres.Cuts.compare
#print axioms CurvedFibres.Cuts.compare_ae
#print axioms CurvedFibres.Cuts.compare_normalized_ae
#print axioms CurvedFibres.grouped_suffix
#print axioms CurvedFibres.angleLaw_eq
#print axioms CurvedFibres.paired_cut
#print axioms CurvedFibres.high_switch
#print axioms CurvedFibres.Split.kept_ball
#print axioms CurvedFibres.rare_history
#print axioms CurvedFibres.Split.discarded_le
#print axioms CurvedFibres.rare_cost
#print axioms CurvedFibres.Split.main_factor
#print axioms CurvedFibres.Spatial.simultaneous
#print axioms CurvedFibres.histories_le
#print axioms CurvedFibres.Split.matches_history
#print axioms CurvedFibres.mesh_loss
#print axioms CurvedFibres.Split.main_exponential
#print axioms CurvedFibres.Split.mainLaw_eq
#print axioms CurvedFibres.Split.convolution
#print axioms CurvedFibres.Split.conditional_main
