import HolomorphicOverlaps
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
    if (`HolomorphicOverlaps).isPrefixOf mod then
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
  unless modules == 138 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants"
  logInfo m!"Dependencies {audit.axioms}"

#print axioms HolomorphicOverlaps.Chart.bend
#print axioms HolomorphicOverlaps.Chart.constants
#print axioms HolomorphicOverlaps.Chart.quadratics
#print axioms HolomorphicOverlaps.Regular.transport
#print axioms HolomorphicOverlaps.append_inner
#print axioms HolomorphicOverlaps.ComplexMotion.real_time
#print axioms HolomorphicOverlaps.Profiles.other_slope
#print axioms HolomorphicOverlaps.Profiles.motion
#print axioms HolomorphicOverlaps.Chart.stage
#print axioms HolomorphicOverlaps.Packet.valid.itinerary
#print axioms HolomorphicOverlaps.Packet.valid.noncritical
#print axioms HolomorphicOverlaps.Reach.comp
#print axioms HolomorphicOverlaps.Stage.flow
#print axioms HolomorphicOverlaps.Stage.read_flow
#print axioms HolomorphicOverlaps.Chart.of_gap
#print axioms HolomorphicOverlaps.Chart.of_failure
#print axioms HolomorphicOverlaps.Regular.linearize
#print axioms HolomorphicOverlaps.DomainSystem.from_gap
#print axioms HolomorphicOverlaps.DomainSystem.from_failure
#print axioms HolomorphicOverlaps.DomainSystem.prescribed
#print axioms HolomorphicOverlaps.Packet.DiskAction.constants
#print axioms HolomorphicOverlaps.Packet.Control.obstructed
#print axioms HolomorphicOverlaps.Packet.Constants.return_bound
#print axioms HolomorphicOverlaps.OriginalDisks.calibrated
#print axioms HolomorphicOverlaps.Packet.Calibration.history_bound
#print axioms HolomorphicOverlaps.Buffered.interpolate
#print axioms HolomorphicOverlaps.Propagation.compact_reach
#print axioms HolomorphicOverlaps.Power.obstruction
#print axioms HolomorphicOverlaps.Packet.Calibration.rate
#print axioms HolomorphicOverlaps.OriginalDisks.returns
#print axioms HolomorphicOverlaps.DomainSystem.returns_of_gap
#print axioms HolomorphicOverlaps.DomainSystem.returns_of_failure
#print axioms HolomorphicOverlaps.DomainSystem.suppression_of_failure
#print axioms HolomorphicOverlaps.DomainSystem.suppression_of_gap
#print axioms HolomorphicOverlaps.DomainSystem.suppression
#print axioms HolomorphicOverlaps.History.Suppression.widen
#print axioms HolomorphicOverlaps.History.Monitor.suppression
#print axioms HolomorphicOverlaps.History.Monitor.estimate
#print axioms HolomorphicOverlaps.History.Trial.schedule
#print axioms HolomorphicOverlaps.History.letters_bits
#print axioms HolomorphicOverlaps.History.letters_budget
#print axioms HolomorphicOverlaps.History.views_card
#print axioms HolomorphicOverlaps.History.Written.recover
#print axioms HolomorphicOverlaps.History.Trial.record
#print axioms HolomorphicOverlaps.History.bits_terminal
#print axioms HolomorphicOverlaps.History.bits_read
#print axioms HolomorphicOverlaps.History.bits_advance
#print axioms HolomorphicOverlaps.History.Trial.integer
#print axioms HolomorphicOverlaps.History.Trial.labels
#print axioms HolomorphicOverlaps.History.Trial.known
#print axioms HolomorphicOverlaps.History.Monitor.next
#print axioms HolomorphicOverlaps.History.Monitor.pay
#print axioms HolomorphicOverlaps.History.Monitor.restore
#print axioms HolomorphicOverlaps.History.Monitor.motion
#print axioms HolomorphicOverlaps.History.Change.fixed
#print axioms HolomorphicOverlaps.History.Reveal.transition
#print axioms HolomorphicOverlaps.History.Monitor.back
#print axioms HolomorphicOverlaps.History.Binning.cell
#print axioms HolomorphicOverlaps.History.monitor
#print axioms HolomorphicOverlaps.Propagation.Reach.through_word
#print axioms HolomorphicOverlaps.History.Knows.cut
#print axioms HolomorphicOverlaps.History.visits
