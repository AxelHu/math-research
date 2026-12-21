import ConicDetection.Scalar

/-!
# Matching and defect identities for layout I

The witness is scaled down by c + (c - 2)e relative to the manuscript.
The cleared polynomial identity still permits e = d.
-/

namespace ConicDetection.Four

variable {F : Type*} [Field F]

set_option maxHeartbeats 1450000 in
theorem fits_I (a b c d e : F) (hb : a = b*c) (ha : a = d*e) (hd : d*(c+(c-2)*e) = c^2-e) :
    Fits .I ⟨a,b,c,d,e⟩ ((c-d)*(c-1)*(c-e)) ![c^2-e,c*(c-e),c-e] := by
  apply fits_of_scalars
  intro t i
  fin_cases t <;> fin_cases i <;>
    simp [lhs, rhs, val, leftPair, rightPair, forward, Sites.aff] <;> grind +ring

set_option maxHeartbeats 1000000 in
theorem defect_I (a b c d e : F) (hb : a = b*c) (ha : a = d*e) (hd : d*(c+(c-2)*e) = c^2-e) :
    delta .I ⟨a,b,c,d,e⟩ ((c-d)*(c-1)*(c-e)) (c^2-e) (c*(c-e)) (c-e) =
      2*a*(c-e)^2*(c-1)^2 := by
  simp [delta, mid, leftPair, rightPair, Sites.aff]
  grind +ring

end ConicDetection.Four
