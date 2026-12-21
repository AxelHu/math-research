import ConicDetection.Scalar

/-!
# Matching and defect identities for layout H
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F]

set_option maxHeartbeats 1450000 in
theorem fits_H (a b c d e : F) (hd : d = 2*a-c) (he : e*(2*b-1) = b) :
    Fits .H ⟨a,b,c,d,e⟩ (2*(a-c)*(b-1)) ![2*b,1,2*b-1] := by
  apply fits_of_scalars
  intro t i
  fin_cases t <;> fin_cases i <;>
    simp [lhs, rhs, val, leftPair, rightPair, forward, Sites.aff] <;> grind +ring

set_option maxHeartbeats 1000000 in
theorem defect_H (a b c d e : F) (hd : d = 2*a-c) (he : e*(2*b-1) = b) :
    delta .H ⟨a,b,c,d,e⟩ (2*(a-c)*(b-1)) (2*b) 1 (2*b-1) =
      8*b*(a-c)*(b-1) := by
  simp [delta, mid, leftPair, rightPair, Sites.aff]
  grind +ring

end ConicDetection.Four
