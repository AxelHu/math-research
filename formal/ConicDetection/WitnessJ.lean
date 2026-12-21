import ConicDetection.Scalar

/-!
# Matching and defect identities for layout J
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F]

set_option maxHeartbeats 1450000 in
theorem fits_J (a b c d e : F) (ha : a = b*d)
    (hc : c*(b*d-2*d+1) = d*(b-d)) (he : e*(b*d-2*b+1) = b*(d-b)) :
    Fits .J ⟨a,b,c,d,e⟩ (d*(b-1)^3*(d-1))
      ![(b-d)*(b*d-1),b*(b*d-2*d+1)*(d-1),-(b*d-2*b+1)*(d-1)] := by
  apply fits_of_scalars
  intro t i
  fin_cases t <;> fin_cases i <;>
    simp [lhs, rhs, val, leftPair, rightPair, forward, Sites.aff] <;> grind +ring

set_option maxHeartbeats 1000000 in
theorem defect_J (a b c d e : F) (ha : a = b*d)
    (hc : c*(b*d-2*d+1) = d*(b-d)) (he : e*(b*d-2*b+1) = b*(d-b)) :
    delta .J ⟨a,b,c,d,e⟩ (d*(b-1)^3*(d-1))
      ((b-d)*(b*d-1)) (b*(b*d-2*d+1)*(d-1)) (-(b*d-2*b+1)*(d-1)) =
      2*b*d*(b-1)^2*(d-1)^2*(b-d)*(b*d-1) := by
  simp [delta, mid, leftPair, rightPair, Sites.aff]
  grind +ring

end ConicDetection.Four
