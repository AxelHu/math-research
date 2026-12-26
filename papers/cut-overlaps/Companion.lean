import CutOverlaps

/-!
# Worked examples and auxiliary estimates

For *Exact overlaps and dimension for stationary measures and conformal
attractors*. All entropy rates in the copying example are in bits.
-/

open CutOverlaps Renewal

-- A stationary concatenation with the actual two halves of the tape.
#check Wall.stationary
#check Wall.same_null
#check Wall.process
#check Wall.full_support

-- A binary process with both extreme likelihood ratios.
#check Cubic.actual
#check Cubic.independent
#check Cubic.diagonal_bound
#check Cubic.boundary_bound
#check Cubic.renewal

-- The nonlinear coding. A measurable reader recovers the expanded stream.
#check products_iff
#check no_chart
#check readStream_measurable
#check readStream_eq
#check bits_of_positions

-- Infinite information between the past and the real point.
#check fragment_law
#check Tests.infinite
#check shared

-- One stationary law gives strict loss and positive product entropy rate.
#check flip_invariant
#check swap_invariant
#check isolated
#check unlike
#check Renewal.Result
#check example_dimension
#check copying_example

-- The redundant generator changes the first sum but preserves the zero.
#check derivative_sums
#check first_sum_strict
#check below
#check above
#check zero_iff
#check pressure_same

-- Uniform changes of law and propagation of smallness.
#check Fields.of_uniformly
#check Fields.report_transfer
#check Reach.continue_once
#check Reach.geometry
#check Reach.propagate
#check Reach.blocked
