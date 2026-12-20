import HolomorphicSpectra
import Lean.Util.CollectAxioms

/-! Collect the axioms of every declaration in all proof modules and the root import. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`HolomorphicSpectra).isPrefixOf mod then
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
  unless modules == 10 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants"
  logInfo m!"Dependencies {audit.axioms}"

#print axioms HolomorphicSpectra.duality
#print axioms HolomorphicSpectra.barrier
#print axioms HolomorphicSpectra.dichotomy
#print axioms HolomorphicSpectra.Strict.cross
#print axioms HolomorphicSpectra.Strict.contact
#print axioms HolomorphicSpectra.Contact.in_hull
#print axioms HolomorphicSpectra.Contact.value
#print axioms HolomorphicSpectra.Contact.exact_range
#print axioms HolomorphicSpectra.Contact.after
#print axioms HolomorphicSpectra.Contact.quotient_value
#print axioms HolomorphicSpectra.Contact.unique_max
#print axioms HolomorphicSpectra.Contact.unique
#print axioms HolomorphicSpectra.Contact.kink
#print axioms HolomorphicSpectra.Envelope.limit
#print axioms HolomorphicSpectra.Contact.lower
#print axioms HolomorphicSpectra.Contact.slopes
#print axioms HolomorphicSpectra.Profile.spatial_bound
#print axioms HolomorphicSpectra.Profile.trial_bound
#print axioms HolomorphicSpectra.Profile.trial_attained
#print axioms HolomorphicSpectra.Profile.rising
#print axioms HolomorphicSpectra.Profile.falling
#print axioms HolomorphicSpectra.Profile.past
#print axioms HolomorphicSpectra.Profile.peak
#print axioms HolomorphicSpectra.Profile.quarter
#print axioms HolomorphicSpectra.Profile.attained_quarter
