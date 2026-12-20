import TwoLines.Fraction

/-!
# Exact differences and the imaginary coordinate

The lower bound holds for arbitrary pairs in the disk, hence includes
all crossing pairs of the real and nonreal branches.
-/

namespace TwoLines

noncomputable section

variable {N : ℕ}

theorem T_sub (i : Letter N) {w v : ℂ} (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    T i w - T i v = (eps N : ℂ) * (w - v) / (denom i w * denom i v) := by
  rw [T, T, add_sub_add_left_eq_sub]
  field_simp [denom_ne_zero i hw, denom_ne_zero i hv]
  unfold denom
  ring

theorem T_ofReal (i : Letter N) (r : ℝ) :
    T i (r : ℂ) = ((p i + eps N * r / (1 - coeff i * r) : ℝ) : ℂ) := by
  unfold T denom
  push_cast
  rfl

variable [NeZero N]

theorem T_norm_sub_le (i : Letter N) {w v : ℂ} (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    ‖T i w - T i v‖ ≤ 4 * eps N * ‖w - v‖ := by
  rw [T_sub i hw hv, norm_div, norm_mul, norm_mul, norm_eps]
  calc
    _ ≤ eps N * ‖w - v‖ / (1/2 * (1/2)) :=
      div_le_div_of_nonneg_left (mul_nonneg (eps_pos N).le (norm_nonneg _))
        (by norm_num) (mul_le_mul (denom_lower i hw) (denom_lower i hv)
          (by norm_num) (norm_nonneg _))
    _ = _ := by ring

theorem T_norm_sub_ge (i : Letter N) {w v : ℂ} (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    (4/9) * eps N * ‖w - v‖ ≤ ‖T i w - T i v‖ := by
  rw [T_sub i hw hv, norm_div, norm_mul, norm_mul, norm_eps]
  calc
    _ = eps N * ‖w - v‖ / (3/2 * (3/2)) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (eps_pos N).le (norm_nonneg _))
      (mul_pos (denom_norm_pos i hw) (denom_norm_pos i hv))
      (mul_le_mul (denom_upper i hw) (denom_upper i hv) (norm_nonneg _) (by norm_num))

theorem T_inj (i : Letter N) {w v : ℂ} (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8)
    (h : T i w = T i v) : w = v := by
  by_contra hne
  have he := T_norm_sub_ge i hw hv
  rw [h, sub_self, norm_zero] at he
  exact (mul_pos (mul_pos (by norm_num) (eps_pos N))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).not_ge he

theorem T_im_le (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    |(T i w).im| ≤ 4 * eps N * |w.im| := by
  have hr : ‖(w.re : ℂ)‖ ≤ 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hw
  have h := (Complex.abs_im_le_norm _).trans (T_norm_sub_le i hw hr)
  have he : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
    rw [sub_eq_iff_eq_add', Complex.re_add_im]
  rw [Complex.sub_im, T_ofReal, Complex.ofReal_im, sub_zero, he, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] at h
  exact h

end
end TwoLines
