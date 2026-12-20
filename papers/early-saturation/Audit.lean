import EarlySaturation
import Lean.Util.CollectAxioms

/-! Audit every declaration in the five proof modules and their root import.
The statement file is elaborated separately. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`EarlySaturation).isPrefixOf mod then
      let mut count := 0
      let mut thms := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => thms := thms + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        count := count + 1
      logInfo m!"{mod} has {count} constants and {thms} proof constants"
      modules := modules + 1
      declarations := declarations + count
      proofs := proofs + thms
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 6 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants"
  logInfo m!"Dependencies {audit.axioms}"

#print axioms EarlySaturation.local_certificate
#print axioms EarlySaturation.pulse_coefficients
#print axioms EarlySaturation.tensor_color_separates
#print axioms EarlySaturation.selector_overlap
#print axioms EarlySaturation.slot_certificate
#print axioms EarlySaturation.terminal_bit
#print axioms EarlySaturation.exact_observation
#print axioms EarlySaturation.visible_count
