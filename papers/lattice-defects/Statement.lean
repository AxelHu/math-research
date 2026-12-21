import LatticeDefects

/-!
Section 6 of the free-square paper. The density conclusions use one
generation of disjoint squares and a finite-orbit inequality. The cost
theorem transfers them to a compact model with finite zero-profile set.
-/

open LatticeDefects

#print Orbit
#print box
#print marks
#print Packing
#print ReturnEntropy.squareLaw
#print FarLaw
#print PolygonData
#print DenseAt

#check Orbit.orbitMean
#check energy_le_marks
#check southwest
#check packing_count
#check choose_exponent
#check fixed_generation
#check absorb_square
#check drop_edge
#check square_at_generation
#check near_quadratic
#check PolygonData.farLaw
#check near_quadratic_of_polygons
#check lift_count
#check DenseAt.raise_threshold

#print Model
#print Model.perfect
#print Model.neutral
#print Model.anchors
#check DenseAt.losses
#check Model.detection
#check Model.transition
#check Model.padded_cost
#check Model.cost_of_density
#check Model.cost

#print axioms near_quadratic_of_polygons
#print axioms DenseAt.raise_threshold
#print axioms Model.cost
