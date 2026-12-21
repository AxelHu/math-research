import UniformInverseImages
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check every project declaration and its transitive dependencies. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`UniformInverseImages).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        if ci.isPartial then throwError "partial {name}"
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
  unless m == 1 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants, {audit.axioms}"

#print axioms UniformInverseImages.hits_cover
#print axioms UniformInverseImages.Window.charge_lower
#print axioms UniformInverseImages.Window.overlap_charge
#print axioms UniformInverseImages.Window.tube_count
#print axioms UniformInverseImages.uniform_tube_bound
#print axioms UniformInverseImages.zero_cost_of_covers
#print axioms UniformInverseImages.fibre_dimension_bound
#print axioms UniformInverseImages.zero_fibre
#print axioms UniformInverseImages.common_event
