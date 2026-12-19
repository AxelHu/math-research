import MultiplicativeConvolutions.SmoothLawEnergy
import MultiplicativeConvolutions.MeasureLawFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The retained-cylinder L2 step: apply the power Fourier bound on
the scaled annulus to the actual convolution, with the correct
rescaling Jacobian. -/
noncomputable section
namespace MultiplicativeConvolutions.AnnularSmoothedEnergy
open Set Filter MeasureTheory Metric
open MultiplicativeConvolutions.NormSquareFourier
open MultiplicativeConvolutions.RealGaussianEnergy
open MultiplicativeConvolutions.SmoothLawEnergy
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.MeasureLawFourier
open scoped RealInnerProductSpace FourierTransform ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem lintegral_reflected_dilation (F : V→ℝ≥0∞) (hF : Measurable F) {τ : ℝ} (hτ : 0<τ) :
    (∫⁻ ξ,F (τ•(-ξ))) = ENNReal.ofReal (τ^Module.finrank ℝ V)⁻¹*(∫⁻ ξ,F ξ) := by
  have hm : Measurable (fun ξ : V=> (-τ)•ξ) := (continuous_const.smul continuous_id).measurable
  have H :
      Measure.map (fun ξ : V=> (-τ)•ξ) volume =
        ENNReal.ofReal (τ^Module.finrank ℝ V)⁻¹ • (volume : Measure V) := by
    rw [Measure.map_addHaar_smul volume (neg_ne_zero.mpr hτ.ne'),abs_inv,abs_pow,abs_neg,abs_of_pos hτ]
  have he (ξ : V) : τ•(-ξ)=(-τ)•ξ := by rw [smul_neg,neg_smul]
  simp_rw [he]
  rw [←lintegral_map hF hm,H,lintegral_smul_measure,smul_eq_mul]

theorem smoothed_annular_l2 (μ ν : Measure V) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : V→ℂ} (hfi : Integrable f) (hfc : Continuous f) (hfF : Integrable (𝓕 f))
    {K : ℝ} (hK : ∀ x,‖f x‖≤K) {W D L U τ : ℝ}
    (hW : ∀ ξ,‖𝓕 f ξ‖≤W)
    (hF : ∀ ξ,𝓕 f ξ≠0→L≤‖ξ‖ ∧ ‖ξ‖≤U)
    (hN : ∀ ξ,τ*L≤‖ξ‖→‖ξ‖≤τ*U→‖NormSquareFourier.charFun ν ξ‖≤D)
    (hτ : 0<τ) (c : V) :
    (∫⁻ x,ENNReal.ofReal (‖smoothLaw (affineLaw (convolveLaw μ ν) c τ) f x‖^2)) ≤
      ENNReal.ofReal (W^2*D^2)*ENNReal.ofReal (τ^Module.finrank ℝ V)⁻¹*
        (∫⁻ ξ in closedBall (0:V) (τ*U),ENNReal.ofReal (‖NormSquareFourier.charFun μ ξ‖^2)) := by
  let B := closedBall (0:V) (τ*U)
  let F (ξ : V) := B.indicator (fun z=>ENNReal.ofReal (‖NormSquareFourier.charFun μ z‖^2)) ξ
  have hFmeas : Measurable F :=
    (ENNReal.continuous_ofReal.measurable.comp ((continuous_actual_charFun μ).norm.pow 2).measurable).indicator
      isClosed_closedBall.measurableSet
  rw [smoothLaw_energy _ hfi hfc hfF hK]
  have hPoint (ξ : V) :
      ENNReal.ofReal (‖NormSquareFourier.charFun (affineLaw (convolveLaw μ ν) c τ) (-ξ)‖^2*‖𝓕 f ξ‖^2) ≤
        ENNReal.ofReal (W^2*D^2)*F (τ•(-ξ)) := by
    by_cases hz : 𝓕 f ξ=0
    · simp [hz]
    · have hξ := hF ξ hz
      have hn : ‖τ•(-ξ)‖=τ*‖ξ‖ := by rw [norm_smul,Real.norm_of_nonneg hτ.le,norm_neg]
      have hLo : τ*L≤‖τ•(-ξ)‖ := hn ▸ mul_le_mul_of_nonneg_left hξ.1 hτ.le
      have hHi : ‖τ•(-ξ)‖≤τ*U := hn ▸ mul_le_mul_of_nonneg_left hξ.2 hτ.le
      have hξB : τ•(-ξ)∈B := by simpa only [B,mem_closedBall,dist_zero_right] using hHi
      change _≤ENNReal.ofReal (W^2*D^2)*
        B.indicator (fun z=>ENNReal.ofReal (‖NormSquareFourier.charFun μ z‖^2)) (τ•(-ξ))
      rw [Set.indicator_of_mem hξB,←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        affine_convolved_charFun_norm μ ν]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_pow]
      calc
        _ ≤ ‖NormSquareFourier.charFun μ (τ•(-ξ))‖^2*(D^2*W^2) := by
          rw [mul_assoc]
          gcongr
          · exact hN _ hLo hHi
          · exact hW ξ
        _ = _ := by ring
  refine (lintegral_mono hPoint).trans_eq ?_
  have HH : Measurable (fun ξ : V=>F (τ•(-ξ))) :=
    hFmeas.comp ((continuous_const.smul continuous_neg).measurable)
  rw [lintegral_const_mul _ HH,lintegral_reflected_dilation F hFmeas hτ,mul_assoc]
  congr 2
  exact lintegral_indicator isClosed_closedBall.measurableSet _

end MultiplicativeConvolutions.AnnularSmoothedEnergy
