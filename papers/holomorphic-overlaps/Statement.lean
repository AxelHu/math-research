import HolomorphicOverlaps

/-!
# Plane motions for Preprint 254, Section 5

The chart and two asymptotic profiles are input. Read `Chart.stage`
for the passage to quadratic fields. Given compact trajectories
for such a field, `Stage.read_flow` realizes its time map up to any
positive tolerance with actual comparison words, including legality
of both readings. The proofs of the profile estimates from arbitrarily
close words, the geometric disk construction, entropy estimates and
dimension theorems are outside this formalization.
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
