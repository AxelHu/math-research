import ThreeIndicators.Calculation
import ThreeIndicators.Soundness

/-! The explicit polynomial in (19), with a strictly positive residual. -/

namespace ThreeIndicators

theorem polynomial_residual {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    certificate.den.eval u v + (u^3 + v^3) ≤ certificate.num.eval u v := by
  have h := valid_sound exact_calculation hu hv
  change certificate.den.eval u v + (u*u*u + v*v*v) ≤ certificate.num.eval u v at h
  simpa only [pow_succ,pow_zero,one_mul] using h

theorem polynomial_comparison {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    certificate.den.eval u v ≤ certificate.num.eval u v :=
  le_trans (le_add_of_nonneg_right (by positivity)) (polynomial_residual hu hv)

theorem polynomial_strict {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 < u+v) :
    certificate.den.eval u v < certificate.num.eval u v := by
  apply lt_of_lt_of_le _ (polynomial_residual hu hv)
  apply lt_add_of_pos_right
  rcases lt_or_eq_of_le hu with hu'|hu'
  · positivity
  · have : 0 < v := by linarith
    positivity

end ThreeIndicators
