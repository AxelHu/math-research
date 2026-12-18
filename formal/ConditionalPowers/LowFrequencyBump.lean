import ConditionalPowers.StoppedCellPhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A positive low-frequency test for a Euclidean ball.
The square of the normalized bounded frequency average is bounded
below on the ball, with an explicit constant. -/
noncomputable section
namespace ConditionalPowers.LowFrequencyBump
open MeasureTheory Metric Set GaussianPairs StoppedCellPhase Real
open scoped RealInnerProductSpace ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem wave_sub_one_bound (ξ x : V) :
    ‖wave ξ x-1‖≤(2*π)*‖ξ‖*‖x‖ := by
  rw [wave,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonpos (by linarith [Real.pi_pos] : -2*π≤0)]
  rw [show -(-2*π)=2*π by ring]
  have h : (2*π)*|⟪ξ,x⟫|≤(2*π)*(‖ξ‖*‖x‖) :=
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ x)
      (mul_nonneg (by norm_num) Real.pi_pos.le)
  simpa only [← mul_assoc] using h

def frequencyBump (ω : Measure V) (x : V) := ‖∫ ξ, wave ξ x ∂ω‖^2

omit [FiniteDimensional ℝ V] in
theorem ball_bump_lower (ω : Measure V) [IsProbabilityMeasure ω] (x : V)
    {r : ℝ} (hω : ∀ᵐ ξ ∂ω, ‖ξ‖≤r)
    (hx : (2*π)*r*‖x‖≤1/2) :
    1/4≤frequencyBump ω x := by
  let f (ξ : V) := wave ξ x
  have hf : Integrable f ω := Integrable.of_bound
    ((ObservedGaussian.continuous_wave_pair.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable)
    1 (Filter.Eventually.of_forall fun ξ=>(wave_norm ξ x).le)
  have hsmall : ‖(∫ ξ,f ξ ∂ω)-1‖≤1/2 := by
    rw [← show (∫ _ : V,(1:ℂ) ∂ω) = 1 by simp,← integral_sub hf (integrable_const _)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI := (hf.sub (integrable_const 1)).norm
    calc
      _ ≤ ∫ _ : V,(1:ℝ)/2 ∂ω := by
        apply integral_mono_ae hI (integrable_const _)
        filter_upwards [hω] with ξ hξ
        exact (wave_sub_one_bound ξ x).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ (by positivity)) (norm_nonneg _)).trans hx)
      _ = _ := by simp
  have htri := norm_add_le ((∫ ξ,f ξ ∂ω)-1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at htri
  have htri' := norm_add_le ((∫ ξ,f ξ ∂ω)-1) (-(∫ ξ,f ξ ∂ω))
  have he : (∫ ξ,f ξ ∂ω)-1+(-(∫ ξ,f ξ ∂ω)) = -1 := by ring
  rw [he,norm_neg,norm_one,norm_neg] at htri'
  unfold frequencyBump
  exact le_trans (show (1:ℝ)/4=(1/2)^2 by norm_num).le
    (pow_le_pow_left₀ (by norm_num) (by linarith) 2)

end ConditionalPowers.LowFrequencyBump
