import MultiplicativeConvolutions.KernelSmoothMixture
import MultiplicativeConvolutions.AverageBadBand
/-! The original smoothed component norm is measurable even when its good restrictions are not chosen jointly in the parameter. -/
noncomputable section
namespace MultiplicativeConvolutions.MarkovBandNorm
open MeasureTheory Filter ProbabilityTheory Set
open MultiplicativeConvolutions.KernelSmoothMixture MultiplicativeConvolutions.MeasureBandConvolution
open scoped ENNReal ProbabilityTheory
variable {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def bandNorm (μ : Measure V) (f : V→ℂ) := ∫ x,‖smoothLaw μ f x‖
theorem measurable_norm (κ : Kernel X V) [IsFiniteKernel κ] {f : V→ℂ} (hf : Continuous f) :
    Measurable (fun z=>bandNorm (κ z) f) := by
  have H:StronglyMeasurable (fun p : X×V=>‖smoothLaw (κ p.1) f p.2‖) :=
    ((measurable_smoothed κ hf).comp_measurable measurable_swap).norm
  exact H.integral_prod_right'.measurable
theorem norm_cap (μ : Measure V) [IsProbabilityMeasure μ] {f : V→ℂ} (hf : Continuous f) (hi : Integrable f) :
    bandNorm μ f≤∫ x,‖f x‖ := by simpa only [bandNorm,probReal_univ,one_mul] using smoothLaw_l1_bound μ hi hf
theorem norm_integrable (κ : Kernel X V) [IsMarkovKernel κ] (P : Measure X) [IsFiniteMeasure P] {f : V→ℂ}
    (hf : Continuous f) (hi : Integrable f) : Integrable (fun z=>bandNorm (κ z) f) P := by
  apply Integrable.of_bound (measurable_norm κ hf).aestronglyMeasurable (∫ x,‖f x‖)
  apply Eventually.of_forall;intro z
  rw [Real.norm_of_nonneg (show 0≤bandNorm (κ z) f from integral_nonneg fun _=>norm_nonneg _)]
  exact norm_cap _ hf hi
theorem average (κ : Kernel X V) [IsMarkovKernel κ] (P : Measure X) [IsFiniteMeasure P] {f : V→ℂ}
    (hf : Continuous f) (hi : Integrable f) {M : ℝ} (hM : ∀ x,‖f x‖≤M) :
    bandNorm (κ ∘ₘ P) f ≤ ∫ z,bandNorm (κ z) f ∂P := by
  have H:=mixture_bound volume κ P hf hM
  have he (z:X) : (∫⁻ x, ‖smoothLaw (κ z) f x‖ₑ)=ENNReal.ofReal (bandNorm (κ z) f):=
    (ofReal_integral_norm_eq_lintegral_enorm (smoothLaw_integrable _ hi hf)).symm
  have hpos (z:X) : 0≤bandNorm (κ z) f:=integral_nonneg fun x=>norm_nonneg _
  simp only [he] at H
  rw [←ofReal_integral_eq_lintegral_ofReal (norm_integrable κ P hf hi) (Eventually.of_forall hpos),
    ←ofReal_integral_norm_eq_lintegral_enorm (smoothLaw_integrable _ hi hf)] at H
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hpos)).mp H
end MultiplicativeConvolutions.MarkovBandNorm
