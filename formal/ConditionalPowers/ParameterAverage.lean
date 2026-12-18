import ConditionalPowers.ScaledBand
import ConditionalPowers.BandGain

/-! Averaging the checked cell localization only takes the square root
of the integrated frequency energy; no new geometric factor is lost. -/
noncomputable section
namespace ConditionalPowers.ParameterAverage
open MeasureTheory SpatialBand Set
open scoped ENNReal

variable {U : Type*} [MeasurableSpace U]

theorem half_pow_sq (a : ℝ≥0∞) : (a^(1/2:ℝ))^(2:ℕ)=a := by
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- A bound for the averaged L¹ field from the actual per-parameter
localized L¹ inequalities and their average Fourier energy. -/
theorem average_cell (σ : Measure U) (hσ : σ univ≤1)
    (f E : U→ℝ≥0∞) (hm : AEMeasurable E σ) (C K D : ℝ≥0∞)
    (h : ∀ᵐ u ∂σ, f u≤C+(K*E u)^(1/2:ℝ))
    (hE : (∫⁻ u, E u ∂σ)≤D) :
    (∫⁻ u,f u ∂σ)≤C+(K*D)^(1/2:ℝ) := by
  let Q (u : U) := (K*E u)^(1/2:ℝ)
  have hQ : AEMeasurable Q σ := ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
    (aemeasurable_const.mul hm)
  have hB : (∫⁻ u,Q u ∂σ) ≤ (K*D)^(1/2:ℝ) := by
    have H := cs_integral σ Q hQ
    simp only [Q,half_pow_sq] at H
    rw [lintegral_const_mul'' _ hm] at H
    refine H.trans (ENNReal.rpow_le_rpow ?_ (by norm_num))
    exact (mul_le_of_le_one_right' hσ).trans (mul_le_mul_right hE _)
  calc
    _ ≤ ∫⁻ u,C+Q u ∂σ := lintegral_mono_ae h
    _ = C*σ univ + ∫⁻ u,Q u ∂σ := by rw [lintegral_add_left measurable_const,lintegral_const]
    _ ≤ _ := add_le_add (mul_le_of_le_one_right' hσ) hB

end ConditionalPowers.ParameterAverage
