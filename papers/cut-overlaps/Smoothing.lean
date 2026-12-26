import CutOverlaps

/-!
# Polynomial smoothing of rotations

Appendix A of *Exact overlaps and dimension for stationary measures
and conformal attractors*. The subgroup is the algebraic commutator
of the identity component of the compact rotation group.

In the joint statement below the starting scale comes before the
choice of a power. The number of factors can be chosen uniformly
over a bounded interval of nonnegative powers.
-/

open CutOverlaps.Dictionary.MetricCode

-- The closure used to define the rotation label is unnecessary.
#check Derived.exact_derived
#check Derived.actual
#check Derived.kernel_eq
#check Appendix.normalizes

-- A.1. Actual dimension, polynomial degree, moment and the spread
-- conclusion from any density bounded almost everywhere by two.
#check Gauge.dimension
#check Gauge.balls
#check Glow.Kernel
#check Glow.kernel
#check Glow.polynomial_noise

-- Intermediate estimates on the group and on left cosets.
#check Cascade.derived_estimate
#check Port.Close
#check Appendix.tests

-- A.2. Signed products in a prescribed order, with interleaved
-- deterministic factors, including conditioning on a tuple of labels.
#check Port.Result
#check Port.Products
#check Port.Products.ordered
#check Port.Products.on_events
#check Port.Products.words
#check Port.sim_ac_spread

-- The same kernel and recovery constant in A.1 and A.2.
-- This statement takes the compact group and Haar probability as inputs.
#check Appendix.smoothing
