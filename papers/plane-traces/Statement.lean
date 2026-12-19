import PlaneTraces

/-! Numerical conclusions of the plane-curve formula. The input is the
layer formula, with the last two dimensions supplied at the endpoint. -/
open PlaneTraces

#print SameLayers
#print LowerRegular
#print Admissible
#check SameLayers.step
#check truncated_substitution
#check next_layer_loss

#check sum_diagonal
#check layer_vanishes
#check transform_even
#check transform_odd
#check transform_eq_closed
#check penultimate_coefficient
#check regular_length
#check boundary_length
#check boundary_range
#check plane_length

#print layerTotal
#print closedLength

example : layerTotal 1 3 = 1364 := by
  rw [plane_length _ _ (by decide)]
  decide

example : layerTotal 2 3 = 24476 := by
  rw [plane_length _ _ (by decide)]
  decide

example : layerTotal 3 3 = 439204 := by
  rw [plane_length _ _ (by decide)]
  decide
