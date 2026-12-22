import PrimeEntropy

open PrimeEntropy

/-! Binary supporting lines and the full-cycle strengthening. -/

#print Shift.mix
#print Shift.edge
#print Shift.gerberSlope
#print Shift.gerberOffset
#check Shift.pinsker_tv
#check Shift.sub_le_tv_shiftOne
#check Shift.perm_tangent
#check Shift.edge_split
#check Shift.edges_le
#check Tail.adjacent_le
#check Shift.shiftOne_adjacent
#check Shift.shiftOne_combined
#check Shift.line_scaled
#check Shift.line_orbits
#check Shift.orbit_combined

/-! Partial laws and the sharing of the entropy gain. -/

#print Tail.Φ
#print Tail.J
#print Tail.marginal
#check Tail.J_nonneg
#check Tail.event_le_J
#check Tail.collision_le
#check Tail.Φ_mono
#check Tail.Φ_add_lower
#check Tail.sharp_cap
#check Tail.return_cost
#check Tail.allocate
#check Tail.centered_term
#check Tail.cost_tangent

#print axioms Shift.perm_tangent
#print axioms Shift.orbit_combined
#print axioms Tail.sharp_cap
#print axioms Tail.return_cost
#print axioms Tail.allocate
