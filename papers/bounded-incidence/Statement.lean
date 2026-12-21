import BoundedIncidence

/-!
# The finite comparison in Lemma 1.1

Use the positive entries of the coupling as `E`, the projections as
`row` and `col`, the two short laws as `w, v`, and their exponential
tilts as `u, t`. The column tilt is `s`. With `T = 2^(B * ‖parameter‖)`,
division by ln 2 converts the conclusion to the units of the paper.
-/

open BoundedIncidence

#print BoundedIncidence.Bounded
#print mass
#print partition
#check fiber_bounds
#check cut_defect
#print axioms BoundedIncidence.cut_defect
