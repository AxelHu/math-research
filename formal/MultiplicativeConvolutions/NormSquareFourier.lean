import MultiplicativeConvolutions.FairCoinFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The squared genuine law Fourier transform is the characteristic
function of the difference of two independent samples. -/
noncomputable section
namespace MultiplicativeConvolutions.NormSquareFourier
open Set Filter MeasureTheory Complex
open MultiplicativeConvolutions.FairCoinFourier
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def charFun (μ : Measure V) (ξ : V) : ℂ := ∫ x,phase ⟪ξ,x⟫ ∂μ

theorem continuous_phase : Continuous phase :=
  Complex.continuous_exp.comp (((Complex.continuous_ofReal.comp
    (continuous_const.mul continuous_id)).mul_const _))

theorem phase_add (t s : ℝ) : phase (t+s)=phase t*phase s := by
  unfold phase
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_neg (t : ℝ) : phase (-t)=conj (phase t) := by
  unfold phase
  rw [←Complex.exp_conj, map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,mul_neg,Complex.ofReal_neg,neg_mul]

omit [BorelSpace V] in
theorem ofReal_sq_charFun (μ : Measure V) (ξ : V) :
    ((‖charFun μ ξ‖^2 : ℝ):ℂ) =
      ∫ x,∫ y,phase ⟪ξ,x-y⟫ ∂μ ∂μ := by
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  have hφ (x y : V) : phase ⟪ξ,x-y⟫=phase ⟪ξ,x⟫*conj (phase ⟪ξ,y⟫) := by
    rw [inner_sub_right,sub_eq_add_neg,phase_add,phase_neg]
  calc
    _ = charFun μ ξ*conj (charFun μ ξ) := mul_comm _ _
    _ = ∫ x,phase ⟪ξ,x⟫*conj (charFun μ ξ) ∂μ := (integral_mul_const _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      change phase ⟪ξ,x⟫*conj (∫ y,phase ⟪ξ,y⟫ ∂μ) = ∫ y,phase ⟪ξ,x-y⟫ ∂μ
      have H := integral_conj (μ:=μ) (f:=fun y : V=>phase ⟪ξ,y⟫)
      calc
        _ = phase ⟪ξ,x⟫*(∫ y,conj (phase ⟪ξ,y⟫) ∂μ) := congrArg (fun z=>phase ⟪ξ,x⟫*z) H.symm
        _ = ∫ y,phase ⟪ξ,x⟫*conj (phase ⟪ξ,y⟫) ∂μ := (integral_const_mul _ _).symm
        _ = _ := integral_congr_ae (Eventually.of_forall (fun y=>(hφ x y).symm))

omit [BorelSpace V] in
theorem charFun_norm_le (μ : Measure V) [IsFiniteMeasure μ] (ξ : V) :
    ‖charFun μ ξ‖≤μ.real univ := by
  unfold charFun
  calc
    _ ≤ ∫ x,‖phase ⟪ξ,x⟫‖ ∂μ := norm_integral_le_integral_norm _
    _ = _ := by simp only [phase_norm,integral_const,smul_eq_mul,mul_one]

end MultiplicativeConvolutions.NormSquareFourier
