import Lean.Util.CollectAxioms
import ECDigits
import ECRounding
import ECMeeting
import ECRetention
import ECArea
import ECObservation

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `ECDigits,
    `ECRounding,
    `ECMeeting,
    `ECRetention,
    `ECArea,
    `ECObservation
  ]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      modules := modules + 1
      let mut count := 0
      for n in data.constNames do
        let some info := env.checked.get.find? n | throwError "missing {n}"
        if info.isUnsafe then throwError "unsafe {n}"
        match info with
        | .axiomInfo _ => throwError "local axiom {n}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect n).run env).run state
        state := st
      proofs := proofs + count
      logInfo m!"AUDIT {mod} {count} proof constants"
  unless modules == targets.length do throwError "module count {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check ContactLaw.symbol_decodes
#check ContactLaw.injective_code
#check ContactLaw.five
#check ContactLaw.gap
#check ContactLaw.GapData.decodes
#check ContactLaw.GapData.probability
#check ContactLaw.decay_margin
#check ContactLaw.charge
#check ContactLaw.forced_contact
#check ContactLaw.product_cost
#check ContactLaw.join
#check ContactLaw.high_mass
#check ContactLaw.budget
#check ContactLaw.cap_area
#check ContactLaw.area
#check ContactLaw.change_at_one
#check ContactLaw.pair_tail
#check ContactLaw.signed_test
#check ContactLaw.finite_witness
#check ContactLaw.coefficient
#print axioms ContactLaw.five
#print axioms ContactLaw.GapData.probability
#print axioms ContactLaw.forced_contact
#print axioms ContactLaw.product_cost
#print axioms ContactLaw.budget
#print axioms ContactLaw.area
#print axioms ContactLaw.finite_witness
