import MultiplicativeConvolutions.RealGaussianEnergy
import Mathlib.Analysis.Fourier.Convolution

/-! Fourier transform and L1 control of convolution of a continuous
integrable band kernel with an arbitrary finite law, using the actual
Lebesgue/Haar translation and Fubini, not a density of the law. -/
noncomputable section
namespace MultiplicativeConvolutions.MeasureBandConvolution
open Set Filter MeasureTheory Complex
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.NormSquareFourier
open scoped RealInnerProductSpace FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def smoothLaw (μ : Measure V) (f : V→ℂ) (x : V) := ∫ y,f (x-y) ∂μ
def negPhase (ξ x : V) := phase (-⟪x,ξ⟫)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_negPhase (ξ : V) : Continuous (negPhase ξ) :=
  continuous_phase.comp ((continuous_id.inner continuous_const).neg)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem negPhase_norm (ξ x : V) : ‖negPhase ξ x‖=1 := phase_norm _

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem negPhase_add (ξ x y : V) : negPhase ξ (x+y)=negPhase ξ x*negPhase ξ y := by
  rw [negPhase,inner_add_left,neg_add,phase_add]
  rfl

theorem fourier_as_phase (f : V→ℂ) (ξ : V) :
    𝓕 f ξ=∫ x,negPhase ξ x*f x := by
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [negPhase,phase,smul_eq_mul,mul_neg,neg_mul]

theorem integrate_translates (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfi : Integrable f) (hfc : Continuous f) :
    Integrable (fun p : V×V=>f (p.1-p.2)) (volume.prod μ) := by
  refine (integrable_prod_iff' (hfc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).2 ⟨?_,?_⟩
  · exact Eventually.of_forall hfi.comp_sub_right
  · have H : (fun y : V=>∫ x,‖f (x-y)‖)=(fun _=>∫ x,‖f x‖) :=
      funext fun y=>integral_sub_right_eq_self (fun x=>‖f x‖) y
    change Integrable (fun y : V=>∫ x,‖f (x-y)‖) μ
    rw [H]
    exact integrable_const _

theorem smoothLaw_integrable (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfi : Integrable f) (hfc : Continuous f) : Integrable (smoothLaw μ f) := by
  have H := integrate_translates μ hfi hfc
  exact H.integral_prod_left

theorem smoothLaw_l1_bound (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfi : Integrable f) (hfc : Continuous f) :
    (∫ x,‖smoothLaw μ f x‖) ≤ μ.real univ*(∫ x,‖f x‖) := by
  have H := (integrate_translates μ hfi hfc).norm
  calc
    _ ≤ ∫ x,∫ y,‖f (x-y)‖ ∂μ :=
      integral_mono (smoothLaw_integrable μ hfi hfc).norm H.integral_prod_left
        (fun x=>norm_integral_le_integral_norm _)
    _ = ∫ y,∫ x,‖f (x-y)‖ ∂volume ∂μ := integral_integral_swap H
    _ = _ := by simp only [integral_sub_right_eq_self (fun x=>‖f x‖),integral_const,smul_eq_mul]

theorem fourier_smoothLaw (μ : Measure V) [IsFiniteMeasure μ] {f : V→ℂ}
    (hfi : Integrable f) (hfc : Continuous f) (ξ : V) :
    𝓕 (smoothLaw μ f) ξ = NormSquareFourier.charFun μ (-ξ)*𝓕 f ξ := by
  rw [fourier_as_phase,fourier_as_phase]
  have H : Integrable (Function.uncurry (fun x y=>negPhase ξ x*f (x-y))) (volume.prod μ) :=
    (integrate_translates μ hfi hfc).norm.mono'
      (((continuous_negPhase ξ).comp continuous_fst).mul
        (hfc.comp (continuous_fst.sub continuous_snd))).aestronglyMeasurable
      (Eventually.of_forall (fun p=>by
        change ‖negPhase ξ p.1*f (p.1-p.2)‖≤‖f (p.1-p.2)‖
        rw [norm_mul,negPhase_norm,one_mul]))
  calc
    _ = ∫ x,∫ y,negPhase ξ x*f (x-y) ∂μ := by
      exact integral_congr_ae (Eventually.of_forall fun x=>(integral_const_mul _ _).symm)
    _ = ∫ y,∫ x,negPhase ξ x*f (x-y) ∂volume ∂μ := integral_integral_swap H
    _ = ∫ y,∫ x,negPhase ξ (x+y)*f x ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hShift := integral_sub_right_eq_self (fun x=>negPhase ξ (x+y)*f x) y (μ:=volume)
      simpa only [sub_add_cancel] using hShift
    _ = ∫ y,negPhase ξ y*(∫ x,negPhase ξ x*f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with y
      calc
        _ = ∫ x,negPhase ξ y*(negPhase ξ x*f x) := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [negPhase_add]
          ring
        _ = _ := integral_const_mul _ _
    _ = _ := by
      have Hφ : (∫ y,negPhase ξ y ∂μ)=NormSquareFourier.charFun μ (-ξ) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [negPhase,inner_neg_left,real_inner_comm ξ y]
      calc
        _ = (∫ y,negPhase ξ y ∂μ)*(∫ x,negPhase ξ x*f x) := integral_mul_const _ _
        _ = _ := by rw [Hφ]

end MultiplicativeConvolutions.MeasureBandConvolution
