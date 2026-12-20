import BooleanMixing.Waves

/-! Absolute summability of the cosine expansion allows direct integration
against each complex exponential, including nonreal frequencies. -/

noncomputable section
namespace BooleanMixing

open MeasureTheory Complex Set Filter Topology

def density (b : ℕ → ℝ) (x : ℝ) : ℝ := ∑' i, b i * wave i x

def fourier (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..1, oscillation z x * (f x : ℂ)

theorem wave_bound (i : ℕ) (x : ℝ) : ‖wave i x‖ ≤ 2 := by
  rw [Real.norm_eq_abs, wave]
  have h := abs_le.mp (Real.abs_cos_le_one (frequency i * x))
  exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

theorem density_sum {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (ht : HasSum b 1) (x : ℝ) :
    HasSum (fun i => b i * wave i x) (density b x) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (ht.summable.mul_right 2)
  intro i
  rw [norm_mul, Real.norm_eq_abs (b i), abs_of_pos (hb i)]
  exact mul_le_mul_of_nonneg_left (wave_bound i x) (hb i).le

theorem density_continuous {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (ht : HasSum b 1) :
    Continuous (density b) := by
  refine continuous_tsum (f := fun i x => b i * wave i x)
    (fun i => continuous_const.mul (wave_continuous i))
    (ht.summable.mul_right 2) ?_
  intro i x
  rw [norm_mul, Real.norm_eq_abs (b i), abs_of_pos (hb i)]
  exact mul_le_mul_of_nonneg_left (wave_bound i x) (hb i).le

theorem fourier_sum {b : ℕ → ℝ} (hb : ∀ i, 0 < b i) (ht : HasSum b 1) (z : ℂ) :
    HasSum (fun i => (b i : ℂ) * waveIntegral i z) (fourier (density b) z) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let F := fun (i : ℕ) (x : ℝ) => (b i : ℂ) * (oscillation z x * (wave i x : ℂ))
  let f := fun x : ℝ => oscillation z x * (density b x : ℂ)
  have hm (i : ℕ) : AEStronglyMeasurable (F i) μ :=
    (continuous_const.mul ((oscillation_continuous z).mul
      (Complex.continuous_ofReal.comp (wave_continuous i)))).aestronglyMeasurable
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (oscillation_continuous z).continuousOn
  let bound := fun (i : ℕ) (_ : ℝ) => b i * (C * 2)
  have hbound (i : ℕ) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ bound i x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
      with x hx
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs (b i), abs_of_pos (hb i),
      norm_mul, Complex.norm_real]
    have h := hC x ⟨hx.1.le, hx.2⟩
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h (wave_bound i x) (norm_nonneg _) ((norm_nonneg _).trans h)) (hb i).le
  have hsum : ∀ᵐ x ∂μ, Summable (fun i => bound i x) :=
    Eventually.of_forall (fun _ => ht.summable.mul_right _)
  have hint : Integrable (fun x => ∑' i, bound i x) μ := by
    exact integrableOn_const (s := Ioc (0 : ℝ) 1) (μ := volume)
      (C := ∑' i, b i * (C * 2)) measure_Ioc_lt_top.ne
  have hlim : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (f x) := by
    apply Eventually.of_forall
    intro x
    have h := (Complex.hasSum_ofReal.mpr (density_sum hb ht x)).mul_left (oscillation z x)
    convert h using 1
    funext i
    simp only [F, Complex.ofReal_mul]
    ring
  have h := hasSum_integral_of_dominated_convergence bound hm hbound hsum hint hlim
  have hi (i : ℕ) : (b i : ℂ) * waveIntegral i z = ∫ x, F i x ∂μ := by
    unfold waveIntegral
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact (MeasureTheory.integral_const_mul (μ := μ) (b i : ℂ)
      (fun x => oscillation z x * (wave i x : ℂ))).symm
  simp_rw [hi]
  rw [fourier, intervalIntegral.integral_of_le zero_le_one]
  exact h

end BooleanMixing
