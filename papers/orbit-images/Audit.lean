import OrbitImages
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/orbit-images/Audit.lean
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
    if (`OrbitImages).isPrefixOf mod then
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
  unless m == 6 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms OrbitImages.Quiet.adjoin
#print axioms OrbitImages.common_focus
#print axioms OrbitImages.joint_focus
#print axioms OrbitImages.pivot_step
#print axioms OrbitImages.pivot_recovery
#print axioms OrbitImages.pivot_sum
#print axioms OrbitImages.strict_lift
#print axioms OrbitImages.finite_tests
#print axioms OrbitImages.Specializes.certificate
#print axioms OrbitImages.Specializes.spectrum
#print axioms OrbitImages.Specializes.sublevel
#print axioms OrbitImages.polynomial_conclusions

#print axioms OrbitImages.FiniteOrbits.finite_orbit_iff_component_fixes_compact
#print axioms OrbitImages.ConnectedRank.flags_iff_rank
