import CriticalAbsorption
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the whole namespace. Only
compiler-generated recursion helpers of total definitions may be partial. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CriticalAbsorption).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        if ci.isPartial then
          let .str parent "_unsafe_rec" := name | throwError "partial {name}"
          let some (.defnInfo body) := env.checked.get.find? parent |
            throwError "no definition for {name}"
          unless body.safety == .safe do throwError "non-total {parent}"
          logInfo m!"compiler auxiliary: {name}"
        else
          for dep in ci.getUsedConstantsAsSet do
            if let .str _ "_unsafe_rec" := dep then
              throwError "{name} uses compiler auxiliary {dep}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      count := count+n
      proof := proof+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 19 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms CriticalAbsorption.cutCos_lower
#print axioms CriticalAbsorption.killed_comparison
#print axioms CriticalAbsorption.Step.finite_tilt
#print axioms CriticalAbsorption.Step.third_sq
#print axioms CriticalAbsorption.Step.finite_spectral
#print axioms CriticalAbsorption.Centered.spectral
#print axioms CriticalAbsorption.Centered.corridor_step
#print axioms CriticalAbsorption.Centered.iterate_test
#print axioms CriticalAbsorption.Centered.middle_half
#print axioms CriticalAbsorption.Centered.hard_confinement
#print axioms CriticalAbsorption.Hierarchy.identities
#print axioms CriticalAbsorption.Hierarchy.riccati
#print axioms CriticalAbsorption.Hierarchy.profile_identity
#print axioms CriticalAbsorption.Hierarchy.no_global_solution
#print axioms CriticalAbsorption.Hierarchy.reserve_bound
#print axioms CriticalAbsorption.Hierarchy.budget_summable
#print axioms CriticalAbsorption.family_cap
#print axioms CriticalAbsorption.FamilyLaw.moments
#print axioms CriticalAbsorption.refresh_moments
#print axioms CriticalAbsorption.GenerationLaw.moments
#print axioms CriticalAbsorption.GenerationLaw.survival
#print axioms CriticalAbsorption.GenerationLaw.survival_of_budget
