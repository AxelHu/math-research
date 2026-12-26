import CutOverlaps

/-!
# Linear representation speeds and an explicit smoothing exponent

The distance on an orthogonal group is operator norm distance. For a compact
matrix group with perfect Lie algebra, the same neighborhood works for
every continuous representation in every dimension. The local coefficient
is the target dimension minus one, truncated at zero.

The second part bounds the Haar mean square of the change of a matrix
coefficient on an arbitrary real Hilbert space. Applying it to the regular
representation gives a concrete exponent for products of measures.
-/

open CutOverlaps.Dictionary.MetricCode

-- Tangent pairs, a derivative estimate and the exact chord of a short arc.
#print LinearSpeed.Twin
#check LinearSpeed.lift
#check LinearSpeed.no_vertical
#check LinearSpeed.derivative_bound
#check LinearSpeed.compatible
#check LinearSpeed.arc_formula

-- The chart depends only on the source. No connectedness is needed here.
#check LinearSpeed.chart
#check LinearSpeed.local_bound
#check LinearSpeed.envelope
#check LinearSpeed.eventually_exact

-- The connected, discrete-center formulation of Appendix A.3.
#check LinearSpeed.lipschitz

-- The trace estimate uses one copy of the dimension and no spectral cutoff.
#print LinearSpeed.Profile
#check LinearSpeed.global_profile
#check LinearSpeed.energy
#check LinearSpeed.local_energy
#check LinearSpeed.correlation
#check LinearSpeed.test_bound

-- The dimension is that of the smoothing subgroup, not the ambient matrices.
#print Gauge.dimension
#check LinearSpeed.ratio
#check LinearSpeed.power_price
#print LinearSpeed.exponent
#check LinearSpeed.sharp
#print Resolution.Cap
#print Resolution.Bound
#check LinearSpeed.normalizer
#check LinearSpeed.compact
