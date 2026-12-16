import QuinticTangents.Identities
import Mathlib.Algebra.CharP.Frobenius

/-! The final frame identities, with denominators cleared. -/

namespace HermitianNormals

open QuinticTangents
variable {R : Type*} [CommRing R] [CharP R 2]
open scoped CharTwo

/-- Clearing by the cube of the product in the inverse power sum. -/
theorem inverse_three {a b c d : R} (h : a+b+c+d = 0) :
    (b*c*d)^3 + (a*c*d)^3 + (a*b*d)^3 + (a*b*c)^3 =
      e₃ a b c d * (e₃ a b c d ^ 2 + e₂ a b c d * (a*b*c*d)) := by
  have id : (b*c*d)^3 + (a*c*d)^3 + (a*b*d)^3 + (a*b*c)^3 =
      e₃ a b c d * (e₃ a b c d ^ 2 - 3 * e₂ a b c d * (a*b*c*d))
        + 3*(a*b*c*d)^2*(a+b+c+d) := by
    unfold e₃ e₂
    ring
  rw [id, h]
  simp

theorem inverse_four (a b c d : R) :
    (b*c*d)^4 + (a*c*d)^4 + (a*b*d)^4 + (a*b*c)^4 = e₃ a b c d ^ 4 := by
  have h : b*c*d+a*c*d+a*b*d+a*b*c = e₃ a b c d := by
    unfold e₃
    ring
  have eq := congrArg (iterateFrobenius R 2 2) h
  simpa [map_add, iterateFrobenius_def] using eq

/-- Coefficients of the remaining vector in the two-column frame. -/
theorem frame_pairing {a b c d : R} (h : a+b+c+d = 0) :
    e₃ a b c d ^ 3 * ((b*c*d)^3 + (a*c*d)^3 + (a*b*d)^3 + (a*b*c)^3) +
      (e₃ a b c d ^ 2 + e₂ a b c d * (a*b*c*d)) *
        ((b*c*d)^4 + (a*c*d)^4 + (a*b*d)^4 + (a*b*c)^4) = 0 := by
  rw [inverse_three h, inverse_four]
  apply CharTwo.add_eq_zero.mpr
  ring

theorem ninth_minor (a b : R) :
    a^4*b^9-a^9*b^4 = a^4*b^4*(a^5+b^5) := by
  rw [CharTwo.sub_eq_add]
  ring

omit [CharP R 2] in
/-- With a common factor L, the polar coefficient is L² times
the ninth-power pairing. -/
theorem ninth_polar {I : Type*} [Fintype I] (y z : I → R) (L : R) :
    (∑ i, (L*y i^4*y i)*(L*y i^4*z i)) = L^2 * ∑ i, y i^9*z i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

end HermitianNormals
