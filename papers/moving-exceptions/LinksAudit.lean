import MovingLinks
import Lean.Util.CollectAxioms

/-! Independent audit for the cross-paper supplement, including every proof module. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MovingLinks).isPrefixOf mod then
      modules := modules + 1
      logInfo m!"module {mod} with {data.constNames.size} constants"
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => proofs := proofs + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        declarations := declarations + 1
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 15 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants {audit.axioms}"

#print axioms MovingLinks.ParameterWindows.from_frostman
#print axioms MovingLinks.Similarities.law_eq
#print axioms MovingLinks.Similarities.strict_family
#print axioms MovingLinks.local_motion
#print axioms MovingLinks.original_cell
#print axioms MovingLinks.patch_cell
