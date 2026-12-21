import TrialitySlices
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
    if (`TrialitySlices).isPrefixOf mod then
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
  unless m == 14 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms TrialitySlices.CliffordTrace.mixed_supertrace
#print axioms TrialitySlices.CliffordTrace.dual_bound
#print axioms TrialitySlices.linear_form_gap
#print axioms TrialitySlices.Roots.gap
#print axioms TrialitySlices.distinct_characters
#print axioms TrialitySlices.separation
#print axioms TrialitySlices.arithmetic_layer_energy
#print axioms TrialitySlices.choose_exponents
#print axioms TrialitySlices.bootstrap
#print axioms TrialitySlices.uniform_limit
#print axioms TrialitySlices.Approximation.density
#print axioms TrialitySlices.density_of_layers
