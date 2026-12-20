import HolomorphicOverlaps

/-!
# Plane motions and probabilities of finite return histories for Preprint 254

The last two statements construct the linearization and comparison
words, and bound the probability of a finite return. The original
system is assumed to have a nonreal multiplier, no simultaneous
affine coordinate and arbitrarily close products.

The bound takes the finite transitions and their independence and
recovery rules as input. At marked steps it requires the identities
for the original maps and quantitative bounds on displacement and
on diameters within a label. The analytic and graph arguments now
exclude the obstruction internally. Passage to the required family
of histories and the dimension formula are proved in the paper.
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
