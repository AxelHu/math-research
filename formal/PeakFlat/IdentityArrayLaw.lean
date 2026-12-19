import PeakFlat.NormalizedSimilarityFamily
import PeakFlat.ConvolutionEntropy
import Mathlib.Tactic

/-! With the identity projection and identity slot isometries, the true
normalized array law is precisely the scaled convolution power. -/
noncomputable section
namespace PeakFlat.IdentityArrayLaw
open MeasureTheory Measure Set Module Finset
open ActualArray ActualFourierLaw AffineWindowLaw NormalizedSimilarityFamily
open ScaledSimilarityClosure ConvolutionEntropy LowPassSchwartz
open scoped ENNReal

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]

def identityFamily {a : ℝ} (ha : a≤1) (m : ℕ) : Family (V:=V) (I:=Unit) a m :=
  fun _=>⟨ContinuousLinearMap.id ℝ V,1,⟨ha,le_rfl⟩,by
    intro v
    rw [ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,one_mul]⟩

theorem eq_of_normalized_fourier {μ ν : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ξ,ActualFourierLaw.fourier μ ξ=ActualFourierLaw.fourier ν ξ) :
    μ=ν := by
  apply Measure.ext_of_charFun
  funext ξ
  simpa only [ActualFourierLaw.fourier,smul_smul,
    mul_inv_cancel₀ (show (2*Real.pi)≠0 by positivity),one_smul] using h ((2*Real.pi)⁻¹ • ξ)

theorem identity_array_is_scaled_convolution (ν : Measure V) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : a≤1) (m : ℕ) :
    arrayLaw ν (array (fun _ : Unit=>ContinuousLinearMap.id ℝ V) (identityFamily ha m)) =
      scaleTranslate (convolutionPower ν m) ((Real.sqrt (m:ℝ))⁻¹) 0 := by
  let S := (Real.sqrt (m:ℝ))⁻¹
  letI : IsProbabilityMeasure (convolutionPower ν m) := convolutionPower_probability ν m
  letI : IsFiniteMeasure (scaleTranslate (convolutionPower ν m) S 0) := isFiniteMeasure_map _ _
  apply eq_of_normalized_fourier
  intro ξ
  rw [arrayLaw_fourier,fourier_scaleTranslate,fourier_convolutionPower]
  have hF (j : index (I:=Unit) m) :
      ((array (fun _ : Unit=>ContinuousLinearMap.id ℝ V) (identityFamily ha m)) j).adjoint ξ=S • ξ := by
    change ((S • ContinuousLinearMap.id ℝ V).comp (ContinuousLinearMap.id ℝ V)).adjoint ξ = S • ξ
    rw [ContinuousLinearMap.comp_id,map_smul,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply]
  simp only [hF,Finset.prod_const,Finset.card_univ,phase,inner_zero_left,mul_zero,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,one_mul]
  congr 1
  simp [index,Fintype.card_sigma]

#print axioms identity_array_is_scaled_convolution
end PeakFlat.IdentityArrayLaw
