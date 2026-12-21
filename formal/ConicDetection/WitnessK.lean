import ConicDetection.Scalar

/-!
# Matching and defect identities for layout K
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F]

set_option maxHeartbeats 1450000 in
theorem fits_K (a b c d e : F) (ha : a*c = c+c*e-e) (hb : b*e = e+c*e-c) (hd : d = c+e-c*e) :
    Fits .K ⟨a,b,c,d,e⟩ ((c-1)*(e-1)*(c-e)) ![-c*e,-e,-c] := by
  apply fits_of_scalars
  intro t i
  fin_cases t <;> fin_cases i <;>
    simp [lhs, rhs, val, leftPair, rightPair, forward, Sites.aff] <;> grind +ring

set_option maxHeartbeats 1000000 in
theorem defect_K (a b c d e : F) (ha : a*c = c+c*e-e) (hb : b*e = e+c*e-c) (hd : d = c+e-c*e) :
    delta .K ⟨a,b,c,d,e⟩ ((c-1)*(e-1)*(c-e)) (-c*e) (-e) (-c) =
      -4*c*e*(c-1)*(e-1)*(c-e) := by
  simp [delta, mid, leftPair, rightPair, Sites.aff]
  grind +ring

end ConicDetection.Four
