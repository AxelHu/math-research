import NonicTraces

/-! Algebraic cancellation and the collision count. Constructing the
correction and finding the pencils are geometric steps in the paper. -/
open NonicTraces

#print Cancellations
#print second
#check exact_quadratic
#check cancel_pole
#check binary_cancel_pole
#print crossWeight
#check collision_balance
#check collision_exclusion
#check plane_collision_gap
#check plane_collision_exclusion
#check nonic_cutoff

example : 99 * 25 + 4 * 27 * 27 < 4 * 27 * (2 * 25) :=
  (plane_collision_gap 9 (by decide)).2
