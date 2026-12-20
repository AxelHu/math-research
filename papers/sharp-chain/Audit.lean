import SharpChain
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sharp-chain/Audit.lean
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
    if (`SharpChain).isPrefixOf mod then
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
  unless m == 105 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms SharpChain.edge_estimates
#print axioms SharpChain.Path.path_bound
#print axioms SharpChain.finite_support_geometry
#print axioms SharpChain.sharp_chain
#print axioms SharpChain.Sample.sampled_bound
#print axioms SharpChain.measure_bound
#print axioms SharpChain.sharp_measure
#print axioms SharpChain.Separation.uniform_gap
#print axioms SharpChain.Profile.profile_exact
#print axioms SharpChain.Profile.uniform_exact
#print axioms SharpChain.Profile.joint_exact
#print axioms SharpChain.Profile.total_exact
#print axioms SharpChain.Profile.uniform_total_exact
#print axioms SharpChain.Profile.finite_deficit
#print axioms SharpChain.Profile.finite_strict
#print axioms SharpChain.Profile.approach_sharp
#print axioms SharpChain.Profile.unrestricted_exact
#print axioms SharpChain.Profile.rank_three_attained
#print axioms SharpChain.Profile.ambient_profile_exact
#print axioms SharpChain.Profile.ambient_joint_exact
#print axioms SharpChain.Profile.whole_width_exact
#print axioms SharpChain.Profile.whole_width_total
#print axioms SharpChain.Profile.Witness.probability
#print axioms SharpChain.Profile.law_profile_exact
#print axioms SharpChain.Profile.law_joint_exact
#print axioms SharpChain.Profile.law_uniform_total_exact
#print axioms SharpChain.Profile.law_total_exact
#print axioms SharpChain.Profile.law_ambient_joint
#print axioms SharpChain.Profile.law_width_total
#print axioms SharpChain.Profile.measure_width
#print axioms SharpChain.Profile.measure_sharp_least
#print axioms SharpChain.Profile.measure_sharp_finite
#print axioms SharpChain.Profile.Carried.deficit
#print axioms SharpChain.Profile.Carried.strict
#print axioms SharpChain.Profile.finite_attainment_iff
