import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-! The local calculation for the determinant of the Frobenius
direct image. In a frame, pairs are coefficients of 1 and t over
the subring of functions of t². -/
namespace BinaryTransverse
namespace Local
variable {R : Type*} [CommRing R]

def sectionValue (a b : R → R) (t : R) := a (t ^ 2) + t * b (t ^ 2)
def det (a b c d : R) := a*d - b*c

variable [CharP R 2]

private theorem two_zero : (2 : R) = 0 := by
  simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero R 2

/-- The product modulo the component in the scalar basis vector
is given by the determinant in characteristic two. -/
theorem scalar_and_det (a b c d t : R) :
    (a + t*b) * (c + t*d) = (a*c + t^2*(b*d)) + t * det a b c d := by
  calc
    _ = (a*c + t^2*(b*d)) + t * det a b c d + 2*t*b*c := by unfold det; ring
    _ = _ := by rw [two_zero, zero_mul, zero_mul, zero_mul, add_zero]

theorem frobenius_shift (t ε : R) (h : ε^2 = 0) : (t+ε)^2 = t^2 := by
  rw [add_sq, h, two_zero]
  simp

/-- Evaluate a pair on the first infinitesimal neighborhood of
the diagonal. The two coefficient functions can be arbitrary. -/
theorem normal_coefficient (a b c d : R → R) (t ε : R) (h : ε^2 = 0) :
    sectionValue a b (t+ε) * sectionValue c d t -
      sectionValue a b t * sectionValue c d (t+ε) =
      ε * det (a (t^2)) (b (t^2)) (c (t^2)) (d (t^2)) := by
  unfold sectionValue det
  rw [frobenius_shift t ε h]
  calc
    _ = ε * (a (t ^ 2) * d (t ^ 2) - b (t ^ 2) * c (t ^ 2)) -
        2*ε*(a (t ^ 2) * d (t ^ 2) - b (t ^ 2) * c (t ^ 2)) := by ring
    _ = _ := by rw [two_zero, zero_mul, zero_mul, sub_zero]

theorem discriminant (a b : R) : a^2 - 4*b = a^2 := by
  rw [show (4 : R) = 2*2 by ring, two_zero]
  simp

end Local
end BinaryTransverse
