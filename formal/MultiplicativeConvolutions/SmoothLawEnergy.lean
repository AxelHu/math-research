import MultiplicativeConvolutions.BandParseval

/-! Exact L2 energy of genuine smoothing by a bounded integrable band
whose Fourier transform is integrable. -/
noncomputable section
namespace MultiplicativeConvolutions.SmoothLawEnergy
open Set Filter MeasureTheory
open MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.BandParseval
open scoped RealInnerProductSpace FourierTransform ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
theorem smoothLaw_continuous (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfc : Continuous f) {K : ℝ} (hK : ∀ x,‖f x‖≤K) : Continuous (smoothLaw μ f) :=
  continuous_of_dominated
    (fun _=>(hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x=>Eventually.of_forall (fun y=>hK (x-y))) (integrable_const _)
    (Eventually.of_forall (fun _=>hfc.comp (continuous_id.sub continuous_const)))

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem smoothLaw_norm_le (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    {K : ℝ} (hK : ∀ x,‖f x‖≤K) (y : V) :
    ‖smoothLaw μ f y‖≤μ.real univ*K :=
  by simpa only [smoothLaw,mul_comm] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall (fun x=>hK (y-x))))

theorem fourier_norm_le_integral_norm (f : V→ℂ) (ξ : V) :
    ‖𝓕 f ξ‖≤∫ x,‖f x‖ := by
  rw [fourier_as_phase]
  calc
    _ ≤ ∫ x,‖negPhase ξ x*f x‖ := norm_integral_le_integral_norm _
    _ = _ := by simp_rw [norm_mul,negPhase_norm,one_mul]

theorem integrable_sq_of_integrable_bounded {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X→ℂ} (hg : Integrable g ν) {K : ℝ} (hK : ∀ x,‖g x‖≤K) :
    Integrable (fun x=>‖g x‖^2) ν :=
  (hg.norm.mul_const K).mono' (hg.aestronglyMeasurable.norm.pow 2)
    (Eventually.of_forall (fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),pow_two]
      exact mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _)))

theorem smoothLaw_energy (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfi : Integrable f) (hfc : Continuous f) (hfF : Integrable (𝓕 f))
    {K : ℝ} (hK : ∀ x,‖f x‖≤K) :
    (∫⁻ x,ENNReal.ofReal (‖smoothLaw μ f x‖^2)) =
      ∫⁻ ξ,ENNReal.ofReal (‖NormSquareFourier.charFun μ (-ξ)‖^2*‖𝓕 f ξ‖^2) := by
  let g := smoothLaw μ f
  have hg : Integrable g := smoothLaw_integrable μ hfi hfc
  have hgc := smoothLaw_continuous μ hfc hK
  have hF : Integrable (𝓕 g) := by
    have H := hfF.norm.const_mul (μ.real univ)
    have hMeas : AEStronglyMeasurable (𝓕 g) volume := by
      have hEq : 𝓕 g=(fun ξ=>NormSquareFourier.charFun μ (-ξ)*𝓕 f ξ) :=
        funext (fourier_smoothLaw μ hfi hfc)
      rw [hEq]
      exact ((MultiplicativeConvolutions.RealGaussianEnergy.continuous_actual_charFun μ).comp
        continuous_neg).aestronglyMeasurable.mul hfF.aestronglyMeasurable
    refine H.mono' hMeas (Eventually.of_forall (fun ξ=>?_))
    rw [show 𝓕 g ξ=NormSquareFourier.charFun μ (-ξ)*𝓕 f ξ from fourier_smoothLaw μ hfi hfc ξ,norm_mul]
    exact mul_le_mul_of_nonneg_right (charFun_norm_le μ _) (norm_nonneg _)
  have hg2 := integrable_sq_of_integrable_bounded hg (smoothLaw_norm_le μ hK)
  have hF2 := integrable_sq_of_integrable_bounded hF (fourier_norm_le_integral_norm g)
  have eF (ξ : V) : ‖𝓕 g ξ‖^2=‖NormSquareFourier.charFun μ (-ξ)‖^2*‖𝓕 f ξ‖^2 := by
    rw [show 𝓕 g ξ=NormSquareFourier.charFun μ (-ξ)*𝓕 f ξ from fourier_smoothLaw μ hfi hfc ξ,
      norm_mul,mul_pow]
  change _=∫⁻ ξ,ENNReal.ofReal (‖NormSquareFourier.charFun μ (-ξ)‖^2*‖𝓕 f ξ‖^2)
  simp_rw [←eF]
  rw [←ofReal_integral_eq_lintegral_ofReal hg2 (Eventually.of_forall (fun _=>sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hF2 (Eventually.of_forall (fun _=>sq_nonneg _)),
    transform_parseval hgc hg hF]

end MultiplicativeConvolutions.SmoothLawEnergy
