import JointRank
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/joint-rank/Audit.lean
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
    if (`JointRank).isPrefixOf mod then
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
  unless m == 13 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms JointRank.gain_eq_layers
#print axioms JointRank.gain_eq_score_cut
#print axioms JointRank.cut_le_of_optimal
#print axioms JointRank.total_eq_joint
#print axioms JointRank.payment_eq_layers
#print axioms JointRank.paid_eq_layers
#print axioms JointRank.all_bound
#print axioms JointRank.annular_bound_of_top
#print axioms JointRank.grid_min_bound
#print axioms JointRank.rounding_le
#print axioms JointRank.grid_cut
#print axioms JointRank.realPaid_le_cut
#print axioms JointRank.real_all_bound
#print axioms JointRank.real_annular_bound_of_top
#print axioms JointRank.RankTable.flag
#print axioms JointRank.RankTable.discrete_flag
#print axioms JointRank.jointRank_sub_partial
#print axioms JointRank.rankTable_of_linear
#print axioms JointRank.common_bases
#print axioms JointRank.basisWidth_spec
#print axioms JointRank.active_outputs_span
#print axioms JointRank.active_inputs_independent
#print axioms JointRank.active_inputs_span
#print axioms JointRank.basis_flag
#print axioms JointRank.basis_bound
#print axioms JointRank.basis_annular
#print axioms JointRank.uniform_tests
#print axioms JointRank.TestBound.proper
#print axioms JointRank.TestBound.dyadic_vectors
#print axioms JointRank.paid_split
#print axioms JointRank.two_interval_bound
#print axioms JointRank.dyadic_gap_exists
#print axioms JointRank.TestBound.dyadic_annular
