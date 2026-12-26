import CutOverlaps

/-!
# Smoothing without a spectral expansion

The first statement concerns the speed of real orthogonal representations.
The next group concerns the double cone at any real gain. A signed product
with at least four independent factors has a continuous density after this
noise. With twenty factors the error is at most one quarter. The last
statement tests the product without any noise at polynomial resolution.
-/

open CutOverlaps.Dictionary.MetricCode

#check Resolution.lipschitz

-- The double cone and the cap relative to normalized Haar measure on a coset.
#check Cone.cone
#check Resolution.double_formula
#check Resolution.blur_probability
#check Resolution.short
#check Resolution.addNoise
#check Resolution.density
#check Resolution.regular
#print Resolution.Cap

-- The original cap is retained even at a point of equality.
#check Resolution.blend_mass
#check Resolution.correct
#check Resolution.continuum
#check Resolution.windows
#check Port.combine
#check Port.mixed
#check Resolution.compact
#print Resolution.Bound
#check Resolution.dominated

-- The Lipschitz condition is local to the final coset.
#print Resolution.Local
#check Resolution.polynomial

#print axioms CutOverlaps.Dictionary.MetricCode.Resolution.lipschitz
#print axioms CutOverlaps.Dictionary.MetricCode.Resolution.compact
#print axioms CutOverlaps.Dictionary.MetricCode.Resolution.polynomial
