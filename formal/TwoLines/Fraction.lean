import TwoLines.Parameters

/-!
# Uniform estimates for the real fractional-linear maps on the disk
-/

namespace TwoLines

noncomputable section

variable {N : ℕ}

private theorem norm_coeff_mul_le (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    ‖(coeff i : ℂ) * w‖ ≤ 1/2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ 1/16 * 8 := mul_le_mul (abs_coeff_le i) hw (norm_nonneg _) (by norm_num)
    _ = _ := by norm_num

theorem denom_lower (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    1/2 ≤ ‖denom i w‖ := by
  refine le_trans ?_ (norm_sub_norm_le (1 : ℂ) ((coeff i : ℂ) * w))
  rw [norm_one]
  linarith [norm_coeff_mul_le i hw]

theorem denom_upper (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    ‖denom i w‖ ≤ 3/2 := by
  refine le_trans (norm_sub_le (1 : ℂ) ((coeff i : ℂ) * w)) ?_
  rw [norm_one]
  linarith [norm_coeff_mul_le i hw]

theorem denom_norm_pos (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    0 < ‖denom i w‖ :=
  lt_of_lt_of_le (by norm_num) (denom_lower i hw)

theorem denom_ne_zero (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    denom i w ≠ 0 :=
  norm_pos_iff.mp (denom_norm_pos i hw)

theorem T_hasDerivAt (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    HasDerivAt (T i) (dT i w) w := by
  have hd := ((hasDerivAt_id' w).const_mul (coeff i : ℂ)).const_sub 1
  have hn := (hasDerivAt_id' w).const_mul (eps N : ℂ)
  refine ((hn.div hd (denom_ne_zero i hw)).const_add (p i : ℂ)).congr_deriv ?_
  unfold dT denom
  ring

variable [NeZero N]

@[simp] theorem norm_eps (N : ℕ) [NeZero N] : ‖(eps N : ℂ)‖ = eps N := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eps_pos N)]

theorem T_sub_p_le (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    ‖T i w - (p i : ℂ)‖ ≤ 16 * eps N := by
  rw [T, add_sub_cancel_left, norm_div, norm_mul, norm_eps]
  calc
    _ ≤ eps N * 8 / (1/2) := div_le_div₀
      (mul_nonneg (eps_pos N).le (by norm_num))
      (mul_le_mul_of_nonneg_left hw (eps_pos N).le) (by norm_num) (denom_lower i hw)
    _ = _ := by ring

theorem T_norm_lower (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    1 - 16 * eps N ≤ ‖T i w‖ := by
  have h := norm_sub_norm_le (p i : ℂ) (T i w)
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h
  linarith [T_sub_p_le i hw, one_le_abs_p i]

theorem T_ne_zero (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) : T i w ≠ 0 := by
  apply norm_pos_iff.mp
  linarith [T_norm_lower i hw, eps_le N]

theorem dT_ne_zero (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) : dT i w ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.mpr (eps_pos N).ne')
    (pow_ne_zero _ (denom_ne_zero i hw))

theorem dT_norm_le (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    ‖dT i w‖ ≤ 4 * eps N := by
  rw [dT, norm_div, norm_pow, norm_eps]
  calc
    _ ≤ eps N / ((1/2)^2) := div_le_div_of_nonneg_left
      (eps_pos N).le (by norm_num) (pow_le_pow_left₀ (by norm_num) (denom_lower i hw) _)
    _ = _ := by ring

end
end TwoLines
