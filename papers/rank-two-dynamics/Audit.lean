import RankTwoDynamics
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/rank-two-dynamics/Audit.lean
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
    if (`RankTwoDynamics).isPrefixOf mod then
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
  unless m == 34 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms LinearRate.RankTwo.stability
#print axioms LinearRate.RankTwo.diffuse_limits
#print axioms LinearRate.RankTwo.winner_geometric
#print axioms LinearRate.RankTwo.winner_limits
#print axioms LinearRate.RankTwo.multiple_uniform
#print axioms LinearRate.RankTwo.multiple_limits
#print axioms LinearRate.RankTwo.sharp_perturbation
#print axioms LinearRate.RankTwo.concentration_eq
#print axioms LinearRate.RankTwo.multiple_ratio_equal
#print axioms LinearRate.RankTwo.stable_tail_equal
#print axioms LinearRate.RankTwo.stable_linear_equal
#print axioms LinearRate.RankTwo.stable_step_mass_equal
#print axioms LinearRate.RankTwo.Fan.sharp_coefficients
