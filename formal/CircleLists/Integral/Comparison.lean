import CircleLists.Integral.Gaussian

/-! Positive comparison after averaging in the frequency variable.
The reference amplitude may itself be a product of line masks. -/
noncomputable section
open MeasureTheory
namespace CircleLists.Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {A : X → ℂ} {B D : X → ℝ}

theorem positive_average (hB : Measurable B) (hi : Integrable B μ)
    (hD : Measurable D) (H : ℝ) :
    averageCycle μ (fun x => (B x : ℂ)) D 0 H =
      ↑(∫ x, B x * dualBell (H * D x) ∂μ) := by
  have hB' : Measurable (fun x => (B x : ℂ)) := by fun_prop
  rw [cycle_dual hB' hi.ofReal hD]
  refine Eq.trans ?_ (integral_complex_ofReal (μ := μ) (f := fun x => B x * dualBell (H * D x)))
  apply integral_congr_ae
  filter_upwards with x
  simp [wave]

/-- The estimate is valid for every centre and scale, including when the
cycle integral has complex values before or after averaging. -/
theorem gaussian_comparison
    (hA : Measurable A) (hB : Measurable B) (hi : Integrable B μ)
    (hD : Measurable D) (h : ∀ᵐ x ∂μ, ‖A x‖ ≤ B x) (u H : ℝ) :
    ‖averageCycle μ A D u H‖ ≤ (averageCycle μ (fun x => (B x : ℂ)) D 0 H).re := by
  have hAi : Integrable A μ := hi.mono' hA.aestronglyMeasurable h
  have hBi : Integrable (fun x => B x * dualBell (H * D x)) μ := by
    apply hi.mono'
    · apply Measurable.aestronglyMeasurable
      unfold dualBell
      fun_prop
    filter_upwards [h] with x hx
    have h0 := (norm_nonneg _).trans hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (dual_pos _).le)]
    exact mul_le_of_le_one_right h0 (dual_le_one _)
  rw [positive_average hB hi hD, Complex.ofReal_re, cycle_dual hA hAi hD]
  apply le_trans (norm_integral_le_integral_norm _)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hBi
  filter_upwards [h] with x hx
  rw [norm_mul, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (dual_pos _)]
  exact mul_le_mul_of_nonneg_right hx (dual_pos _).le

end CircleLists.Integral
