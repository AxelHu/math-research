import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Locally at a marked point of the Hermitian section. -/

namespace HermitianNormals
variable {R I : Type*} [CommRing R] [CharP R 2] [Fintype I]

theorem frob16 {ξ a b : R} (h : ξ ∣ a - b) (fixed : b^16 = b) :
    ξ ∣ a - a^16 := by
  have e : a^16 - b^16 = (a-b)^16 := by
    simpa [iterateFrobenius_def] using (map_sub (iterateFrobenius R 2 4) a b).symm
  have j : ξ ∣ a^16 - b^16 := e.symm ▸ dvd_trans h (dvd_pow_self _ (by decide : 16 ≠ 0))
  rw [fixed] at j
  simpa using dvd_sub h j

theorem orthog (u v : I → R) (h : (∑ i, u i ^ 4 * v i) = 0) :
    (∑ i, u i ^ 16 * v i ^ 4) = 0 := by
  have zp := congrArg (iterateFrobenius R 2 2) h
  rw [map_sum, map_zero] at zp
  simpa [map_mul, iterateFrobenius_def, ← pow_mul] using zp

/-- If Y is congruent to an F16 point to order b, pairing with
the fourth powers of any tangent column has order at least b. -/
theorem contact (u v w : I → R) (ξ : R)
    (fixed : ∀ i, w i ^ 16 = w i)
    (marked : ∀ i, ξ ∣ u i - w i)
    (tangent : (∑ i, u i ^ 4 * v i) = 0) :
    ξ ∣ ∑ i, u i * v i ^ 4 := by
  have h : ξ ∣ ∑ i, (u i - u i^16) * v i^4 :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (frob16 (marked i) (fixed i)) _
  simpa only [sub_mul, Finset.sum_sub_distrib, orthog u v tangent, sub_zero] using h

theorem tangent_pencil (u v : I → R) (a b : R)
    (pu : (∑ i, u i ^ 5) = 0) (pv : (∑ i, v i ^ 5) = 0)
    (uv : (∑ i, u i ^ 4 * v i) = 0) (vu : (∑ i, u i * v i ^ 4) = 0) :
    (∑ i, (a*u i + b*v i)^5) = 0 := by
  have h : ∀ x y : R, (a*x + b*y)^5 =
      a^5*x^5 + b^5*y^5 + a^4*b*(x^4*y) + a*b^4*(x*y^4) := by
    intro x y
    have p : (a*x + b*y)^4 = (a*x)^4 + (b*y)^4 := by
      simpa [iterateFrobenius_def] using map_add (iterateFrobenius R 2 2) (a*x) (b*y)
    rw [pow_succ _ 4, p]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, pu, pv, uv, vu, mul_zero, add_zero]

omit [CharP R 2] in
theorem psi_factor (x y c d : R) :
    x^5 * (y^4*d) - (x^4*c) * y^5 = (x*y)^4 * (x*d - c*y) := by
  ring

end HermitianNormals
