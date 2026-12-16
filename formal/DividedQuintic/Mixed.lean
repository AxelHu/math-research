import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! The mixed term in the divided derivative and the frame-change law. -/

namespace DividedQuintic
variable {R I : Type*} [CommRing R] [CharP R 2] [Fintype I]

theorem sq_add (a b : R) : (a+b)^2 = a^2+b^2 :=
  map_add (frobenius R 2) a b

theorem fourth_add (a b : R) : (a+b)^4 = a^4+b^4 := by
  simpa [iterateFrobenius_def] using map_add (iterateFrobenius R 2 2) a b

theorem sum_fourth (u : I → R) : (∑ i, (u i)^4) = (∑ i, u i)^4 := by
  exact (map_sum (iterateFrobenius R 2 2) u Finset.univ).symm

theorem mixed (S T : I → R) (a b F G M : R)
    (fifth : (∑ i, S i ^ 5) = 0)
    (b₀ : (∑ i, S i ^ 4 * T i) = F*b)
    (A : (∑ i, S i ^ 3 * T i ^ 2) = G^2)
    (m : (∑ i, S i ^ 2 * T i ^ 3) = M) :
    (∑ i, (a*S i^4+b*T i^4)^3*S i^8) =
      b^2*(a*G^8+b*(M^2+(F*a)*(F*b))^2) := by
  have e : ∀ x y : R, (a*x^4+b*y^4)^3*x^8 =
      a^3*(x^5)^4 + a^2*b*(x^4*y)^4 + a*b^2*(x^3*y^2)^4 + b^3*(x^2*y^3)^4 := by
    intro x y
    rw [pow_succ _ 2, sq_add]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_fourth, fifth, b₀, A, m]
  rw [sq_add]
  ring

theorem change_frame (S T : I → R) (s a b G M : R)
    (fifth : (∑ i, S i ^ 5) = 0)
    (a₀ : (∑ i, T i ^ 5) = a)
    (b₀ : (∑ i, S i ^ 4 * T i) = b)
    (ortho : (∑ i, S i * T i ^ 4) = 0)
    (A : (∑ i, S i ^ 3 * T i ^ 2) = G^2)
    (m : (∑ i, S i ^ 2 * T i ^ 3) = M) :
    (∑ i, S i^2*(T i+s*S i)^3)^2 +
      (∑ i, (T i+s*S i)^5)*(∑ i, S i^4*(T i+s*S i)) =
      M^2+a*b+s^2*G^4 := by
  have e : ∀ x y : R, x^2*(y+s*x)^3 =
      x^2*y^3+s*(x^3*y^2)+s^2*(x^4*y)+s^3*x^5 := by
    intro x y
    rw [pow_succ _ 2, sq_add]
    ring
  have e' : ∀ x y : R, (y+s*x)^5 =
      y^5+s*(x*y^4)+s^4*(x^4*y)+s^5*x^5 := by
    intro x y
    rw [pow_succ _ 4, fourth_add]
    ring
  have e'' : ∀ x y : R, x^4*(y+s*x) = x^4*y+s*x^5 := by intros; ring
  simp only [e, e', e'', Finset.sum_add_distrib, ← Finset.mul_sum, fifth, a₀,
    b₀, ortho, A, m, sq_add, mul_zero, add_zero]
  calc
    _ = M^2+a*b+s^2*G^4 + (s^4*b^2+s^4*b^2) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

end DividedQuintic
