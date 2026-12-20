import TwoLines.Chart
import TwoLines.Fraction

/-!
# The logarithmic lifts

The signed argument of every logarithm lies in the disk of radius 1/8
centred at 1. The chosen branches therefore extend across the boundary
of the closed square.
-/

namespace TwoLines

noncomputable section

variable {N : ℕ}

private theorem exp_height (i : Letter N) :
    Complex.exp (2 * ((height i : ℂ) * Complex.I)) = (sign i : ℂ) * Complex.I := by
  have h : 2 * ((height i : ℂ) * Complex.I) =
      (sign i : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
    unfold height
    push_cast
    ring
  rw [h]
  rcases sign_cases i with hs | hs
  · rw [hs, Complex.ofReal_one, one_mul, one_mul, Complex.exp_pi_div_two_mul_I]
  · rw [hs, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.exp_neg,
        Complex.exp_pi_div_two_mul_I, Complex.inv_I, neg_one_mul]

variable [NeZero N]

theorem value_sub_one_le (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    ‖value i z - 1‖ ≤ 1/8 := by
  have he : value i z - 1 =
      (sign i : ℂ) * (T i (H z) - (p i : ℂ)) + ((sign i * p i - 1 : ℝ) : ℂ) := by
    unfold value
    push_cast
    ring
  rw [he]
  refine le_trans (norm_add_le _ _) ?_
  rw [norm_mul, norm_sign, one_mul, Complex.norm_real, Real.norm_eq_abs]
  linarith [T_sub_p_le i (H_norm_box hz).le, sign_mul_p_sub_one_le i, eps_le N]

theorem value_re_pos (i : Letter N) {z : ℂ} (hz : z ∈ box) : 0 < (value i z).re := by
  have h := (Complex.abs_re_le_norm _).trans (value_sub_one_le i hz)
  rw [Complex.sub_re, Complex.one_re] at h
  linarith [(abs_le.mp h).1]

theorem value_mem_slitPlane (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    value i z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (value_re_pos i hz))

theorem value_ne_zero (i : Letter N) {z : ℂ} (hz : z ∈ box) : value i z ≠ 0 := by
  intro h
  have hn := value_re_pos i hz
  rw [h, Complex.zero_re] at hn
  exact lt_irrefl 0 hn

theorem log_value_norm_le (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    ‖Complex.log (value i z)‖ ≤ 3/16 := by
  have h := value_sub_one_le i hz
  have hb := Complex.norm_log_one_add_half_le_self
    (show ‖value i z - 1‖ ≤ 1/2 by linarith)
  rw [add_sub_cancel] at hb
  linarith

theorem f_sub_level_le (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    ‖f i z - (height i : ℂ) * Complex.I‖ ≤ 3/32 := by
  rw [f, add_sub_cancel_left, norm_div, Complex.norm_ofNat]
  linarith [log_value_norm_le i hz]

theorem f_norm_lt (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    ‖f i z‖ < 1 := by
  have h := (norm_sub_norm_le (f i z) ((height i : ℂ) * Complex.I)).trans (f_sub_level_le i hz)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      height, abs_div, abs_mul, abs_sign, one_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h
  linarith [Real.pi_lt_d2]

theorem f_mem_U (i : Letter N) {z : ℂ} (hz : z ∈ box) : f i z ∈ U :=
  ⟨(Complex.abs_re_le_norm _).trans_lt (f_norm_lt i hz),
    (Complex.abs_im_le_norm _).trans_lt (f_norm_lt i hz)⟩

theorem f_mem_box (i : Letter N) {z : ℂ} (hz : z ∈ box) : f i z ∈ box :=
  U_subset_box (f_mem_U i hz)

theorem H_f (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    H (f i z) = T i (H z) := by
  have hs : (sign i : ℂ) * (sign i : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, sign_mul_self, Complex.ofReal_one]
  rw [H, f, mul_add, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), Complex.exp_add,
      exp_height, Complex.exp_log (value_ne_zero i hz), value]
  calc
    _ = -(Complex.I * Complex.I) * ((sign i : ℂ) * (sign i : ℂ)) * T i (H z) := by ring
    _ = _ := by rw [hs, Complex.I_mul_I, neg_neg, mul_one, one_mul]

end
end TwoLines
