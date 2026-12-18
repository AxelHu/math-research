import MultiplicativeConvolutions.ScaledBandTaylor
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The paper's actual low-pass cutoff and annular dyadic differences
as Schwartz functions. Their Fourier supports and mass are exact. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicSchwartzCutoff
open Set Filter MeasureTheory Metric FourierTransform
open MultiplicativeConvolutions.ScaledSchwartzBands
open MultiplicativeConvolutions.MeasureBandConvolution
open MultiplicativeConvolutions.FairCoinFourier
open scoped RealInnerProductSpace FourierTransform SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def cutoffBump (V : Type*) [NormedAddCommGroup V] : ContDiffBump (0:V) :=
  ⟨1,2,by norm_num,by norm_num⟩

def cutoff (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    𝓢(V,ℂ) :=
  ((cutoffBump V).hasCompactSupport.comp_left (g:=Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (cutoffBump V).contDiff)

omit [MeasurableSpace V] [BorelSpace V] in
theorem cutoff_one (ξ : V) (hξ : ‖ξ‖≤1) : cutoff V ξ=1 := by
  change ((cutoffBump V ξ:ℝ):ℂ)=1
  rw [(cutoffBump V).one_of_mem_closedBall (by simpa [cutoffBump,mem_closedBall,dist_zero_right] using hξ)]
  norm_num

omit [MeasurableSpace V] [BorelSpace V] in
theorem cutoff_zero (ξ : V) (hξ : 2≤‖ξ‖) : cutoff V ξ=0 := by
  change ((cutoffBump V ξ:ℝ):ℂ)=0
  rw [(cutoffBump V).zero_of_le_dist (by simpa [cutoffBump,dist_zero_right] using hξ)]
  simp

def lowPass (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : 𝓢(V,ℂ) := 𝓕⁻ (cutoff V)

def dilation {N : ℝ} (hN : N≠0) : V ≃L[ℝ] V where
  toLinearEquiv := LinearEquiv.smulOfNeZero ℝ V N hN
  continuous_toFun := by
    change Continuous (fun x : V=>N•x)
    exact continuous_const.smul continuous_id
  continuous_invFun := by
    change Continuous (fun x : V=>N⁻¹•x)
    exact continuous_const.smul continuous_id

def schwartzScale {N : ℝ} (hN : N≠0) (ψ : 𝓢(V,ℂ)) : 𝓢(V,ℂ) :=
  ((N^Module.finrank ℝ V:ℝ):ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilation hN) ψ

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem schwartzScale_eq {N : ℝ} (hN : N≠0) (ψ : 𝓢(V,ℂ)) :
    (schwartzScale hN ψ : V→ℂ)=scaledBand N ψ := rfl

theorem lowPass_fourier (ξ : V) :
    𝓕 (lowPass V : V→ℂ) ξ=cutoff V ξ := by
  rw [←SchwartzMap.fourier_coe,lowPass,fourier_fourierInv_eq]

theorem lowPass_normalized : (∫ x,lowPass V x)=1 := by
  have H := (lowPass_fourier (0:V)).trans (cutoff_one 0 (by simp))
  rw [fourier_as_phase] at H
  simpa only [negPhase,inner_zero_right,neg_zero,phase_zero,one_mul] using H

def baseBand (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : 𝓢(V,ℂ) :=
  schwartzScale (by norm_num : (2:ℝ)≠0) (lowPass V) - lowPass V

theorem baseBand_fourier (ξ : V) :
    𝓕 (baseBand V : V→ℂ) ξ=cutoff V ((2:ℝ)⁻¹•ξ)-cutoff V ξ := by
  rw [←SchwartzMap.fourier_coe,baseBand]
  change (SchwartzMap.fourierTransformCLM ℂ (_-_)) ξ=_
  rw [map_sub]
  change 𝓕 (schwartzScale (by norm_num : (2:ℝ)≠0) (lowPass V) : V→ℂ) ξ-
    𝓕 (lowPass V : V→ℂ) ξ=_
  rw [schwartzScale_eq,scaledBand_fourier (by norm_num : (0:ℝ)<2),
    lowPass_fourier,lowPass_fourier]

theorem baseBand_annular (ξ : V) (hξ : 𝓕 (baseBand V : V→ℂ) ξ≠0) :
    1≤‖ξ‖ ∧ ‖ξ‖≤4 := by
  rw [baseBand_fourier] at hξ
  have hHalf : ‖(2:ℝ)⁻¹•ξ‖=(2:ℝ)⁻¹*‖ξ‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2⁻¹)]
  constructor
  · by_contra! H
    have H' : ‖(2:ℝ)⁻¹•ξ‖≤1 := by rw [hHalf]; linarith
    exact hξ (by rw [cutoff_one _ H',cutoff_one _ H.le,sub_self])
  · by_contra! H
    have H' : 2≤‖(2:ℝ)⁻¹•ξ‖ := by rw [hHalf]; linarith
    exact hξ (by rw [cutoff_zero _ H',cutoff_zero _ (by linarith),sub_self])

theorem dyadic_difference (N : ℝ) (x : V) :
    scaledBand (2*N) (lowPass V) x-scaledBand N (lowPass V) x=scaledBand N (baseBand V) x := by
  have H := congrFun (schwartzScale_eq (by norm_num : (2:ℝ)≠0) (lowPass V)) (N•x)
  change scaledBand (2*N) (lowPass V) x-scaledBand N (lowPass V) x =
    ((N^Module.finrank ℝ V:ℝ):ℂ)*(schwartzScale (by norm_num : (2:ℝ)≠0) (lowPass V) (N•x)-lowPass V (N•x))
  rw [H]
  simp only [scaledBand,mul_pow,Complex.ofReal_mul,mul_smul]
  ring

end MultiplicativeConvolutions.DyadicSchwartzCutoff
