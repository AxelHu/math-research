import Mathlib

/-! Entire Fourier transform of a probability on a centred arc of length b. -/

noncomputable section

open Real Filter Topology Set MeasureTheory Metric

namespace FlatEndpoints

open scoped ComplexConjugate

def frequency (x : ℝ) : ℂ := ((-2 * π * x : ℝ) : ℂ) * Complex.I

def transform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (frequency x * z) ∂μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ}

theorem frequency_norm {x : ℝ} (hx : 2 * |x| ≤ b) : ‖frequency x‖ ≤ π * b := by
  simp only [frequency, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_pos pi_pos, Complex.norm_I, mul_one]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [mul_le_mul_of_nonneg_left hx pi_pos.le]

theorem integrand_bound {x : ℝ} (hx : 2 * |x| ≤ b) (z : ℂ) :
    ‖Complex.exp (frequency x * z)‖ ≤ exp (π * b * |z.im|) := by
  rw [Complex.norm_exp, exp_le_exp]
  have hr : (frequency x).re = 0 := by simp [frequency]
  rw [Complex.mul_re, hr, zero_mul, zero_sub]
  calc
    _ ≤ |(frequency x).im * z.im| := neg_le_abs _
    _ = |(frequency x).im| * |z.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Complex.abs_im_le_norm _).trans (frequency_norm hx)) (abs_nonneg _)

theorem transform_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] : transform μ 0 = 1 := by
  simp [transform, probReal_univ]

theorem transform_bound (hs : ∀ᵐ x ∂μ, 2 * |x| ≤ b) (z : ℂ) :
    ‖transform μ z‖ ≤ exp (π * b * |z.im|) := by
  have h := norm_integral_le_of_norm_le_const (hs.mono fun _ hx ↦ integrand_bound hx z)
  simpa [transform, probReal_univ] using h

theorem transform_neg_real (μ : Measure ℝ) (t : ℝ) :
    transform μ (-(t : ℂ)) = conj (transform μ t) := by
  unfold transform
  refine Eq.trans ?_ (integral_conj (𝕜 := ℂ) (μ := μ)
    (f := fun x ↦ Complex.exp (frequency x * t)))
  apply integral_congr_ae
  filter_upwards with x
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
  simp [frequency, map_ofNat]

theorem analytic_transform (hb : 0 ≤ b) (hs : ∀ᵐ x ∂μ, 2 * |x| ≤ b) :
    AnalyticOnNhd ℂ (transform μ) univ := by
  let f := fun (z : ℂ) (x : ℝ) ↦ Complex.exp (frequency x * z)
  let df := fun (z : ℂ) (x : ℝ) ↦ f z x * frequency x
  have hcont : ∀ z, Continuous (f z) := by
    intro z
    unfold f frequency
    fun_prop
  have hd : Differentiable ℂ (transform μ) := by
    intro z
    have hint : Integrable (f z) μ := by
      exact Integrable.mono' (integrable_const (exp (π * b * |z.im|)))
        (hcont z).aestronglyMeasurable (hs.mono fun _ hx ↦ integrand_bound hx z)
    have h1 : Continuous (df z) := by
      unfold df f frequency
      fun_prop
    let C := exp (π * b * (‖z‖ + 1)) * (π * b)
    have hbound : ∀ᵐ x ∂μ, ∀ w ∈ ball z 1, ‖df w x‖ ≤ C := by
      filter_upwards [hs] with x hx
      intro w hw
      have hnorm : ‖w‖ ≤ ‖z‖ + 1 := by
        rw [mem_ball, dist_eq_norm] at hw
        linarith [norm_sub_norm_le w z]
      dsimp [df, C]
      rw [norm_mul]
      refine mul_le_mul ((integrand_bound hx w).trans ?_) (frequency_norm hx)
        (norm_nonneg _) (exp_pos _).le
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm w).trans hnorm) (by positivity))
    have hder : ∀ᵐ x ∂μ, ∀ w ∈ ball z 1,
        HasDerivAt (fun w ↦ f w x) (df w x) w := by
      filter_upwards with x
      intro w _
      simpa [f, df] using ((hasDerivAt_id' w).const_mul (frequency x)).cexp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
      (ball_mem_nhds z zero_lt_one) (Eventually.of_forall fun u ↦
        (hcont u).aestronglyMeasurable) hint h1.aestronglyMeasurable
        hbound (integrable_const C) hder).2.differentiableAt
  exact hd.differentiableOn.analyticOnNhd isOpen_univ

end FlatEndpoints
