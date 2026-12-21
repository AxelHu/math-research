import FlatEndpoints.Jensen

/-! The exact circle average for an exponential type estimate with an arc gap. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

theorem integral_abs_sin : ∫ x in (0 : ℝ)..2 * π, |sin x| = 4 := by
  have hc := continuous_sin.abs
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 π) (hc.intervalIntegrable π (2 * π))]
  have first : ∫ x in (0 : ℝ)..π, |sin x| = ∫ x in (0 : ℝ)..π, sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le pi_pos.le] at hx
    exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
  have second : ∫ x in π..2 * π, |sin x| = ∫ x in π..2 * π, -sin x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (show π ≤ 2 * π by linarith [pi_pos])] at hx
    have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hx.1)
      (show x - π ≤ π by linarith [hx.2])
    rw [sin_sub_pi] at hs
    exact abs_of_nonpos (neg_nonneg.mp hs)
  rw [first, second, intervalIntegral.integral_neg, integral_sin, integral_sin,
    cos_zero, cos_pi, cos_two_pi]
  norm_num

theorem circle_type {R : ℝ} (hR : 0 < R) (b : ℝ) :
    circleAverage (fun z : ℂ ↦ π * b * |z.im|) 0 R = 2 * b * R := by
  have he : (fun θ ↦ π * b * |(circleMap 0 R θ).im|) =
      fun θ ↦ π * b * R * |sin θ| := by
    funext θ
    simp [circleMap_zero, Complex.mul_im, Complex.exp_im, Complex.mul_re, abs_mul,
      abs_of_pos hR, mul_assoc]
  rw [circleAverage_def, he, intervalIntegral.integral_const_mul, integral_abs_sin,
    smul_eq_mul]
  field_simp
  ring

theorem jensen_type {F : ℂ → ℂ} {R b : ℝ} (hF : AnalyticOnNhd ℂ F univ)
    (h0 : F 0 = 1) (hR : 0 < R) (hb : 0 ≤ b)
    (hbound : ∀ z, ‖F z‖ ≤ exp (π * b * |z.im|))
    (Z : Finset ℂ) (hz : ∀ z ∈ Z, ‖z‖ ≤ R ∧ F z = 0) :
    ∑ z ∈ Z, log (R / ‖z‖) ≤ 2 * b * R := by
  refine (finite_jensen hF h0 hR Z hz).trans ?_
  rw [← circle_type hR b]
  have hc : Continuous (fun z : ℂ ↦ π * b * |z.im|) := by fun_prop
  refine circleAverage_mono
    (circleIntegrable_log_norm_meromorphicOn (hF.mono (subset_univ _)).meromorphicOn)
    (ContinuousOn.circleIntegrable hR.le hc.continuousOn) ?_
  intro z _
  by_cases he : F z = 0
  · rw [he, norm_zero, log_zero]
    positivity
  exact (log_le_iff_le_exp (norm_pos_iff.mpr he)).mpr (hbound z)

end FlatEndpoints
