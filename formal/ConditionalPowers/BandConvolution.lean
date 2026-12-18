import ConditionalPowers.LocalizedTail
import ConditionalPowers.ObservedGaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Plancherel for the actual smoothed finite law with a compact
frequency cutoff, not an assumed L² multiplier estimate. -/
noncomputable section
namespace ConditionalPowers.BandConvolution
open MeasureTheory GaussianPairs LocalizedTail ObservedGaussian Set
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def negChar (μ : Measure V) (ξ : V) := charFun μ ((-2 * Real.pi) • ξ)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem negChar_eq (μ : Measure V) (ξ : V) :
    negChar μ ξ = ∫ y, wave ξ y ∂μ := by
  unfold negChar
  rw [charFun_apply]
  apply integral_congr_ae
  filter_upwards with y
  unfold wave
  rw [real_inner_smul_right,real_inner_comm y ξ]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem inverse_character (x ξ y : V) : wave ξ (-x) * wave ξ y = wave ξ (-(x-y)) := by
  rw [wave,wave,wave,← Complex.exp_add]
  simp only [inner_neg_right,inner_sub_right]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem negChar_norm (μ : Measure V) [IsFiniteMeasure μ] (ξ : V) :
    ‖negChar μ ξ‖ ≤ μ.real univ := by
  rw [negChar_eq]
  exact (norm_integral_le_integral_norm _).trans (by simp [wave_norm])

theorem inverse_wave (g : SchwartzMap V ℂ) (x : V) :
    (𝓕⁻ (g : V → ℂ)) x = ∫ ξ, wave ξ (-x) * g ξ := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [smul_eq_mul,wave,inner_neg_right]
  exact congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I) * g ξ) (by ring)

/-- Fourier inversion of the product with the actual characteristic
function is exactly spatial convolution with the original finite law. -/
theorem inverse_product (g : SchwartzMap V ℂ) (μ : Measure V) [IsFiniteMeasure μ] (x : V) :
    𝓕⁻ (fun ξ => g ξ * negChar μ ξ) x = smoothed (𝓕⁻ (g : V → ℂ)) μ x := by
  let F (ξ y : V) : ℂ := (wave ξ (-x) * g ξ) * wave ξ y
  have hF : Continuous (Function.uncurry F) := by
    unfold F Function.uncurry
    exact ((continuous_wave_pair.comp (continuous_fst.prodMk continuous_const)).mul
      (g.continuous.comp continuous_fst)).mul continuous_wave_pair
  have hFI : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (integrable_prod_iff hF.measurable.aestronglyMeasurable).2 ⟨?_,?_⟩
    · exact Filter.Eventually.of_forall fun ξ =>
        Integrable.of_bound ((hF.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable)
          ‖g ξ‖ (Filter.Eventually.of_forall (fun y => by simp [F,wave_norm]))
    · simpa only [Function.uncurry_apply_pair,F,norm_mul,wave_norm,one_mul,mul_one,
        integral_const,smul_eq_mul] using g.integrable.norm.const_mul (μ.real univ)
  calc
    _ = ∫ ξ, ∫ y, F ξ y ∂μ := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [F]
      rw [negChar_eq,smul_eq_mul,← mul_assoc]
      have e : Complex.exp ((↑(2 * Real.pi * ⟪ξ,x⟫) : ℂ)*Complex.I) = wave ξ (-x) := by
        rw [wave,inner_neg_right]
        exact congrArg (fun r : ℝ => Complex.exp ((r:ℂ)*Complex.I)) (by ring)
      rw [e]
      exact (integral_const_mul (μ:=μ) (wave ξ (-x) * g ξ) (fun y => wave ξ y)).symm
    _ = ∫ y, ∫ ξ, F ξ y ∂volume ∂μ := integral_integral_swap hFI
    _ = _ := by
      unfold smoothed
      apply integral_congr_ae
      filter_upwards with y
      rw [inverse_wave]
      apply integral_congr_ae
      filter_upwards with ξ
      dsimp only [F]
      rw [mul_right_comm, inverse_character]

/-- The actual smoothed law is Schwartz on both sides of Fourier
inversion when the law is boundedly supported and the frequency
kernel is smooth and compactly supported. -/
theorem convolution_schwartz (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (μ : Measure V) [IsFiniteMeasure μ] (R : ℝ) (hμ : ∀ᵐ y ∂μ, ‖y‖≤R) :
    ∃ f : SchwartzMap V ℂ,
      (∀ x, f x = smoothed (𝓕⁻ (g : V → ℂ)) μ x) ∧
        ∀ ξ, (𝓕 f : SchwartzMap V ℂ) ξ = g ξ * negChar μ ξ := by
  let H : V→ℂ := fun ξ => g ξ * negChar μ ξ
  have hH : HasCompactSupport H := hg.mul_right
  have hdiff : ContDiff ℝ (↑(⊤ : ENat)) H := by
    apply g.smooth'.mul
    unfold negChar
    exact (contDiff_charFun' (fun n => (memLp_top_of_bound measurable_id.aestronglyMeasurable R hμ)
      |>.mono_exponent le_top)).comp (by fun_prop)
  let h := hH.toSchwartzMap hdiff
  have heq (x : V) : (𝓕⁻ (h : SchwartzMap V ℂ) : SchwartzMap V ℂ) x = smoothed (𝓕⁻ (g : V → ℂ)) μ x := by
    change (𝓕⁻ h : SchwartzMap V ℂ) x = _
    rw [show (𝓕⁻ h : SchwartzMap V ℂ) x = (𝓕⁻ (h : V → ℂ)) x from congrFun (SchwartzMap.fourierInv_coe h) x]
    exact inverse_product g μ x
  refine ⟨𝓕⁻ h,heq,?_⟩
  intro ξ
  rw [FourierTransform.fourier_fourierInv_eq]
  rfl

/-- Direct equality of the two L² band energies for the actual finite
observed law and the selected smooth frequency band. -/
theorem band_plancherel (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (μ : Measure V) [IsFiniteMeasure μ] (R : ℝ) (hμ : ∀ᵐ y ∂μ, ‖y‖≤R) :
    (∫ x, ‖smoothed (𝓕⁻ (g : V → ℂ)) μ x‖^2) = ∫ ξ, ‖g ξ * negChar μ ξ‖^2 := by
  obtain ⟨f,hx,hξ⟩ := convolution_schwartz g hg μ R hμ
  simp_rw [← hx, ← hξ]
  exact (SchwartzMap.integral_norm_sq_fourier f).symm

theorem band_plancherel_lintegral (g : SchwartzMap V ℂ) (hg : HasCompactSupport (g : V→ℂ))
    (μ : Measure V) [IsFiniteMeasure μ] (R : ℝ) (hμ : ∀ᵐ y ∂μ, ‖y‖≤R) :
    (∫⁻ x, ‖smoothed (𝓕⁻ (g : V → ℂ)) μ x‖ₑ^2) =
      ∫⁻ ξ, ‖g ξ * negChar μ ξ‖ₑ^2 := by
  obtain ⟨f,hx,hξ⟩ := convolution_schwartz g hg μ R hμ
  have hs (w : SchwartzMap V ℂ) :
      ENNReal.ofReal (∫ x, ‖w x‖^2) = ∫⁻ x, ‖w x‖ₑ^2 := by
    have wi : Integrable (fun x : V => ‖w x‖^(2:ℕ)) volume :=
      (w.memLp 2).integrable_norm_pow (by norm_num : (2:ℕ)≠0)
    calc
      _ = ∫⁻ x : V, ENNReal.ofReal (‖w x‖^(2:ℕ)) :=
        ofReal_integral_eq_lintegral_ofReal wi (Filter.Eventually.of_forall (fun x => sq_nonneg ‖w x‖))
      _ = _ := by simp only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  simp_rw [← hx, ← hξ]
  rw [← hs,← hs,SchwartzMap.integral_norm_sq_fourier]

end ConditionalPowers.BandConvolution
