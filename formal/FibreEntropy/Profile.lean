import FibreEntropy.Dimensions

/-!
# The small- and large-energy regimes of the geometric code

At zero energy the code parameter is sent to zero. The bound then has
no additive constant, including when only one digit is requested.
-/

open Real

namespace FibreEntropy
noncomputable section

def profile (v : ℝ) : ℝ := if v ≤ 1 then v*(1-log v) else 1+log v

def penalty (u v : ℝ) : ℝ := log (1+2*u) + log ((1+u)/u) * (5*v)

variable {v u C G : ℝ}

theorem profile_nonneg (hv : 0 ≤ v) : 0 ≤ profile v := by
  unfold profile
  split
  next h =>
    exact mul_nonneg hv (sub_nonneg.mpr ((Real.log_nonpos hv h).trans (by norm_num)))
  next h =>
    exact add_nonneg (by norm_num) (Real.log_nonneg (le_of_not_ge h))

theorem penalty_bound (hv : 0 < v) : penalty v v ≤ 10 * profile v := by
  unfold penalty profile
  split
  next h =>
    have h₁ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+2*v)
    have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+v)
    have h₃ := Real.log_nonpos hv.le h
    rw [Real.log_div (by positivity) hv.ne']
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.le h₃,
      mul_le_mul_of_nonneg_right (show log (1+v) ≤ 1 by linarith) hv.le]
  next h =>
    have h₀ : 1 < v := lt_of_not_ge h
    have h₁ := Real.log_le_log (by positivity : 0 < 1+2*v) (by linarith : 1+2*v ≤ 3*v)
    rw [Real.log_mul (by norm_num) hv.ne'] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+v)/v)
    have h₃ := mul_le_mul_of_nonneg_right h₂ hv.le
    rw [sub_mul, div_mul_cancel₀ _ hv.ne'] at h₃
    linarith [Real.log_nonneg h₀.le, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

theorem optimize_penalty (hv : 0 ≤ v) (hC : 0 ≤ C)
    (h : ∀ u, 0 < u → G ≤ C * penalty u v) : G ≤ C * (10 * profile v) := by
  rcases hv.eq_or_lt with he|hp
  · subst v
    simp only [profile, zero_le_one, if_true, zero_mul, mul_zero]
    by_contra! hn
    let t := G / (3*(C+1))
    have ht : 0 < t := by unfold t; positivity
    have hh := h t ht
    simp only [penalty, mul_zero, add_zero] at hh
    have he : t * (3*(C+1)) = G := div_mul_cancel₀ _ (by positivity)
    have hu : log (1+2*t) ≤ 2*t := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+2*t)]
    nlinarith [mul_le_mul_of_nonneg_left hu hC, mul_nonneg hC ht.le]
  · exact (h v hp).trans (mul_le_mul_of_nonneg_left (penalty_bound hp) hC)

end
end FibreEntropy
