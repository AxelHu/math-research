import MultiplicativeConvolutions.CoupledKernelTaylor

/-! The scale-N derivative loss for the actual scaled Schwartz band:
two output maps at displacement O(τ²) change the smoothed L1 law
by O(Nτ²). -/
noncomputable section
namespace MultiplicativeConvolutions.ScaledBandTaylor
open Set Filter MeasureTheory
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.IntegratedKernelTranslation
open MultiplicativeConvolutions.CoupledKernelTaylor
open scoped SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {X : Type*} [MeasurableSpace X]

theorem scaledBand_translation_eq {N : ℝ} (hN : 0<N) (ψ : V→ℂ) (p q : V) :
    (∫ x,‖scaledBand N ψ (x-p)-scaledBand N ψ (x-q)‖) =
      ∫ x,‖ψ (x-N•p)-ψ (x-N•q)‖ := by
  let g (z : V) := ψ (z-N•p)-ψ (z-N•q)
  have he (x : V) : scaledBand N ψ (x-p)-scaledBand N ψ (x-q)=scaledBand N g x := by
    simp only [scaledBand,smul_sub,g,mul_sub]
  simp_rw [he]
  exact scaledBand_l1 hN g

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem scaledBand_continuous {N : ℝ} (ψ : 𝓢(V,ℂ)) :
    Continuous (scaledBand N ψ) :=
  continuous_const.mul (ψ.continuous.comp (continuous_const.smul continuous_id))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem scaledBand_bounded {N : ℝ} (hN : 0<N) (ψ : 𝓢(V,ℂ)) (x : V) :
    ‖scaledBand N ψ x‖≤N^Module.finrank ℝ V*(SchwartzMap.seminorm ℝ 0 0 ψ) := by
  rw [scaledBand_norm hN]
  exact mul_le_mul_of_nonneg_left (ψ.norm_le_seminorm ℝ (N•x)) (pow_nonneg hN.le _)

theorem schwartz_deriv_norm_integrable (ψ : 𝓢(V,ℂ)) :
    Integrable (fun x=>‖fderiv ℝ ψ x‖) := by
  exact (SchwartzMap.integrable (μ:=volume) (SchwartzMap.fderivCLM ℝ V ℂ ψ)).norm

theorem scaled_schwartz_translation_l1 {N : ℝ} (hN : 0<N) (ψ : 𝓢(V,ℂ)) (p q : V) :
    (∫ x,‖scaledBand N ψ (x-p)-scaledBand N ψ (x-q)‖)≤
      ‖p-q‖*(N*(∫ x,‖fderiv ℝ ψ x‖)) := by
  rw [scaledBand_translation_eq hN]
  refine (translated_l1_difference (ψ.smooth 1) ψ.integrable (schwartz_deriv_norm_integrable ψ)
    (N•p) (N•q)).trans_eq ?_
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg hN.le]
  ring

theorem actual_scaled_coupled_smoothing_l1 (μ : Measure X) [IsFiniteMeasure μ]
    {F G : X→V} (hF : Measurable F) (hG : Measurable G) {N : ℝ} (hN : 0<N) (ψ : 𝓢(V,ℂ))
    {ε : ℝ} (hErr : ∀ᵐ y ∂μ,‖F y-G y‖≤ε) :
    (∫ x,‖smoothLaw (μ.map F) (scaledBand N ψ) x-smoothLaw (μ.map G) (scaledBand N ψ) x‖)≤
      μ.real univ*ε*(N*(∫ x,‖fderiv ℝ ψ x‖)) :=
  coupled_smoothing_l1_of_translate μ hF hG (scaledBand_continuous ψ)
    (scaledBand_integrable hN ψ) (mul_nonneg hN.le (integral_nonneg (fun _=>norm_nonneg _)))
    (scaled_schwartz_translation_l1 hN ψ) (scaledBand_bounded hN ψ) hErr

end MultiplicativeConvolutions.ScaledBandTaylor
