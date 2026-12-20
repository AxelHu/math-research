import HolomorphicOverlaps

/-!
# Plane motions and probabilities of finite return histories for Preprint 254

The final estimates use the original holomorphic maps, a nonreal
multiplier and the absence of a simultaneous affine coordinate. They
bound the success probability from a trial with a common initial
state, physical comparison identities, displacement tests and the
independence and readability of the marked letter choices.
The lower threshold for the initial precision is constant.

The estimates do not construct the finite trial from an infinite
coding, or deduce the entropy and dimension formulas of the paper.
-/

#check HolomorphicOverlaps.Chart.bend
#check HolomorphicOverlaps.Chart.constants
#check HolomorphicOverlaps.Chart.quadratics
#check HolomorphicOverlaps.Regular.transport
#check HolomorphicOverlaps.append_inner
#check HolomorphicOverlaps.ComplexMotion.real_time
#check HolomorphicOverlaps.Profiles.other_slope
#check HolomorphicOverlaps.Profiles.motion
#check HolomorphicOverlaps.Chart.stage
#check HolomorphicOverlaps.Packet.valid.itinerary
#check HolomorphicOverlaps.Packet.valid.noncritical
#check HolomorphicOverlaps.Reach.comp
#check HolomorphicOverlaps.Stage.flow
#check HolomorphicOverlaps.Stage.read_flow
#check HolomorphicOverlaps.Chart.of_gap
#check HolomorphicOverlaps.Chart.of_failure
#check HolomorphicOverlaps.Regular.linearize
#check HolomorphicOverlaps.DomainSystem.from_gap
#check HolomorphicOverlaps.DomainSystem.from_failure
#check HolomorphicOverlaps.DomainSystem.prescribed
#check HolomorphicOverlaps.Packet.DiskAction.constants
#check HolomorphicOverlaps.Packet.Control.obstructed
#check HolomorphicOverlaps.Packet.Constants.return_bound
#check HolomorphicOverlaps.OriginalDisks.calibrated
#check HolomorphicOverlaps.Packet.Calibration.history_bound
#check HolomorphicOverlaps.Buffered.interpolate
#check HolomorphicOverlaps.Propagation.compact_reach
#check HolomorphicOverlaps.Power.obstruction
#check HolomorphicOverlaps.Packet.Calibration.rate
#check HolomorphicOverlaps.OriginalDisks.returns
#check HolomorphicOverlaps.DomainSystem.returns_of_gap
#check HolomorphicOverlaps.DomainSystem.returns_of_failure
#check HolomorphicOverlaps.DomainSystem.suppression_of_failure
#check HolomorphicOverlaps.DomainSystem.suppression_of_gap
#check HolomorphicOverlaps.DomainSystem.suppression
#check HolomorphicOverlaps.History.Suppression.widen
#check HolomorphicOverlaps.History.Monitor.suppression
#check HolomorphicOverlaps.History.Monitor.estimate
#check HolomorphicOverlaps.History.Trial.schedule
#check HolomorphicOverlaps.History.letters_bits
#check HolomorphicOverlaps.History.letters_budget
#check HolomorphicOverlaps.History.views_card
#check HolomorphicOverlaps.History.Written.recover
#check HolomorphicOverlaps.History.Trial.record
#check HolomorphicOverlaps.History.bits_terminal
#check HolomorphicOverlaps.History.bits_read
#check HolomorphicOverlaps.History.bits_advance
#check HolomorphicOverlaps.History.Trial.integer
#check HolomorphicOverlaps.History.Trial.labels
#check HolomorphicOverlaps.History.Trial.known
#check HolomorphicOverlaps.History.Monitor.next
#check HolomorphicOverlaps.History.Monitor.pay
#check HolomorphicOverlaps.History.Monitor.restore
#check HolomorphicOverlaps.History.Monitor.motion
#check HolomorphicOverlaps.History.Change.fixed
#check HolomorphicOverlaps.History.Reveal.transition
#check HolomorphicOverlaps.History.Monitor.back
#check HolomorphicOverlaps.History.Binning.cell
#check HolomorphicOverlaps.History.monitor
#check HolomorphicOverlaps.Propagation.Reach.through_word
#check HolomorphicOverlaps.History.Knows.cut
#check HolomorphicOverlaps.History.visits
