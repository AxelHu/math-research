import PeakFlat.IdentityArrayLaw
import PeakFlat.FourierCollision
import Mathlib.Tactic

/-! The difference of two independent convolution sums has exactly
the two-strong-block normalized array representation. -/
noncomputable section
namespace PeakFlat.DifferenceArrayLaw
open MeasureTheory Measure Metric Set Module Finset
open ActualArray ActualFourierLaw AffineWindowLaw FourierCollision
open NormalizedSimilarityFamily ScaledSimilarityClosure ConvolutionEntropy
open LowPassSchwartz IdentityArrayLaw
open scoped ENNReal ComplexConjugate RealInnerProductSpace

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V]

def differenceBlock (i : Bool) : V→L[ℝ] V :=
  if i then -ContinuousLinearMap.id ℝ V else ContinuousLinearMap.id ℝ V

def differenceFamily {a : ℝ} (ha : a≤1) (m : ℕ) : Family (V:=V) (I:=Bool) a m :=
  fun _=>⟨ContinuousLinearMap.id ℝ V,1,⟨ha,le_rfl⟩,by
    intro v
    rw [ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,one_mul]⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem difference_adjoint_norm_has_two (x : V) (hx : x≠0) :
    ∃ G : Finset Bool,2≤G.card ∧ ∀ i∈G,(differenceBlock i).adjoint x≠0 := by
  refine ⟨univ,by simp,fun i _=>?_⟩
  cases i <;> simp [differenceBlock,hx]

theorem difference_array_is_scaled_difference (ν : Measure V) [IsProbabilityMeasure ν]
    {a : ℝ} (ha : a≤1) (m : ℕ) :
    arrayLaw ν (array differenceBlock (differenceFamily ha m)) =
      scaleTranslate (differenceLaw (convolutionPower ν m)) ((Real.sqrt (m:ℝ))⁻¹) 0 := by
  let S := (Real.sqrt (m:ℝ))⁻¹
  letI : IsProbabilityMeasure (convolutionPower ν m) := convolutionPower_probability ν m
  letI : IsFiniteMeasure (scaleTranslate (differenceLaw (convolutionPower ν m)) S 0) := isFiniteMeasure_map _ _
  apply eq_of_normalized_fourier
  intro ξ
  rw [arrayLaw_fourier,fourier_scaleTranslate,fourier_even_collision,Fintype.prod_sigma]
  simp only [phase,inner_zero_left,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
  have hf (j : Fin m) :
      (array differenceBlock (differenceFamily ha m) ⟨j,false⟩).adjoint ξ=S • ξ := by
    simp [array,block,differenceBlock,differenceFamily,S,map_smul]
  have ht (j : Fin m) :
      (array differenceBlock (differenceFamily ha m) ⟨j,true⟩).adjoint ξ=-(S • ξ) := by
    simp [array,block,differenceBlock,differenceFamily,S,map_smul]
  have hneg : fourier ν (-(S • ξ))=conj (fourier ν (S • ξ)) := by
    rw [ActualFourierLaw.fourier,smul_neg,charFun_neg,ActualFourierLaw.fourier]
  simp only [Fintype.prod_bool,hf,ht,hneg,mul_comm (conj _),Complex.mul_conj,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←Complex.sq_norm,←Complex.ofReal_pow,←pow_mul]

#print axioms difference_array_is_scaled_difference
end PeakFlat.DifferenceArrayLaw
