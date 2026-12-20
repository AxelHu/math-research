import ThreeIndicators.ClockCertificate

namespace ThreeIndicators

/-- Two monomials ensure strict comparison off the diagonal. -/
def strengthened : Formula :=
  certificate.den + (Formula.cube .gap₁ + Formula.cube .gap₂)

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem exact_calculation : valid 639 154 certificate.num strengthened = true := by
  decide +kernel

end ThreeIndicators
