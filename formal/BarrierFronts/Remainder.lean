import BarrierFronts.Averaging
import Mathlib.Tactic.GCongr

/-!
# Size of both averaging errors

The local length parameter is e = 1 / z. The estimates apply to both
changes of variables, with no bounds on higher derivatives.
-/

namespace BarrierFronts.Periodic

theorem correction_bound {A E q f : ℝ → ℝ} {M e κ z : ℝ}
    (hm : 0 ≤ M) (ha : |A z| ≤ M)
    (he : |E z| ≤ M) (hk : |κ| ≤ M) (hf : |f z| ≤ M*e)
    (hq : |q z| ≤ M*e^2) :
    |correction A E q f κ z| ≤ M^3*e^2 := by
  rw [correction, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ ≤ (|A z * f z^2| + |κ * E z * q z|)/2 := by
      gcongr
      exact abs_add_le _ _
    _ ≤ (M*(M*e)^2 + M*M*(M*e^2))/2 := by
      simp only [abs_mul, abs_pow]
      gcongr
    _ = _ := by ring

theorem residual_bound {M e σ c A κ E q' x x' h : ℝ}
    (hm : 1 ≤ M) (hs : 0 ≤ e) (hs' : e ≤ 1)
    (hσ : |σ| ≤ 1) (hc : |c| ≤ M) (ha : |A| ≤ M)
    (hk : |κ| ≤ M) (he : |E| ≤ M) (hq : |q'| ≤ M*e^3)
    (hx : |x| ≤ M*e) (hd : |x'| ≤ M*e^2) (hh : |h| ≤ M^3*e^2) :
    |residual σ c A κ E q' x x' h| ≤ 6*M^7*e^3 := by
  have hm' : 0 ≤ M := le_trans zero_le_one hm
  rw [residual]
  calc
    _ ≤ |σ| * (|2*A*x*x'| + |κ*E*q'|) + |c| * (|2*σ*x*h| + |h^2|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul c]
      gcongr <;> exact abs_add_le _ _
    _ ≤ 1*(2*M*(M*e)*(M*e^2) + M*M*(M*e^3)) +
        M*(2*1*(M*e)*(M^3*e^2) + (M^3*e^2)^2) := by
      simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
    _ = (3*M^3 + 2*M^5 + M^7*e)*e^3 := by ring
    _ ≤ (3*M^7 + 2*M^7 + M^7*1)*e^3 := by
      gcongr <;> norm_num <;> assumption
    _ = _ := by ring

end BarrierFronts.Periodic
