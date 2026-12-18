import ConditionalPowers.FourierSampling
import ConditionalPowers.SamplingTransfer
import ConditionalPowers.WeightedSampling

/-! The continuous target-energy transfer for the actual finite Fourier
amplitude and its actual Schwartz reproducing kernel. -/
noncomputable section
namespace ConditionalPowers.ActualSampling

open MeasureTheory GaussianPairs FourierSampling SamplingTransfer WeightedSampling
open scoped ENNReal NNReal FourierTransform
variable {V I : Type*} [Fintype I] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
def amplitude (c : I → ℂ) (Z : I → V) (x : V) : ℂ :=
  ∑ i, c i * wave x (Z i)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem amplitude_norm_le (c : I → ℂ) (Z : I → V) (x : V) :
    ‖amplitude c Z x‖ ≤ ∑ i, ‖c i‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => by rw [norm_mul,wave_norm,mul_one]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_amplitude (c : I → ℂ) (Z : I → V) :
    Continuous (amplitude c Z) := by
  unfold amplitude
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_wave (Z i))

def targetKernel (g : SchwartzMap V ℂ) (ω : Measure V) (y : V) : ℝ≥0∞ :=
  ∫⁻ x, ‖g (x-y)‖ₑ ∂ω

/-- The sampling step with the full target kernel envelope retained.
This formulation does not assume a discrete frequency net. -/
theorem target_energy_transfer (g : SchwartzMap V ℂ) (ω : Measure V) [SFinite ω]
    (c : I → ℂ) (Z : I → V) (hG : ∀ i, 𝓕 (g : V → ℂ) (-Z i)=1) :
    (∫⁻ x, ENNReal.ofReal (‖amplitude c Z x‖^2) ∂ω) ≤
      ENNReal.ofReal (∫ x : V, ‖g x‖) *
        ∫⁻ y, targetKernel g ω y * ENNReal.ofReal (‖amplitude c Z y‖^2) := by
  let F (x : V) := ENNReal.ofReal (‖amplitude c Z x‖^2)
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (((continuous_amplitude c Z).norm.pow 2).measurable)
  have hK : Measurable (Function.uncurry fun x y => ‖g (x-y)‖ₑ) := by
    exact (g.continuous.comp (continuous_fst.sub continuous_snd)).enorm.measurable
  refine lintegral_transfer ω volume F F (fun x y => ‖g (x-y)‖ₑ) (targetKernel g ω)
    _ hF hK (fun x => ?_) (fun _ => le_rfl)
  exact reproduce_square_lintegral g (amplitude c Z) (continuous_amplitude c Z)
    (amplitude_norm_le c Z) x (integral_reproduce_amplitude g x Z c hG).symm

end ConditionalPowers.ActualSampling
