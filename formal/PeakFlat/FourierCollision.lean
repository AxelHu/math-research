import PeakFlat.ConvolutionEntropy
import PeakFlat.LowPassProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! The collision law of actual independent convolutions has the
precise even Fourier moment. Average this identity against the
low-pass probability: only actual small differences can contribute. -/
noncomputable section
namespace PeakFlat.FourierCollision
open MeasureTheory Measure Set Metric Real Complex
open LowPassSchwartz ActualFourierLaw ConvolutionEntropy
open scoped RealInnerProductSpace FourierTransform ENNReal ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def differenceLaw (ν : Measure V) : Measure V :=
  (ν.prod ν).map (fun x : V×V=>x.1-x.2)

instance differenceLaw_probability (ν : Measure V) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (differenceLaw ν) :=
  isProbabilityMeasure_map (by
    exact (show Measurable (fun x : V×V=>x.1-x.2) from by fun_prop).aemeasurable)

theorem fourier_differenceLaw (ν : Measure V) [IsProbabilityMeasure ν] (ξ : V) :
    fourier (differenceLaw ν) ξ = (‖fourier ν ξ‖^2:ℝ) := by
  have hSub : Measurable (fun x : V×V=>x.1-x.2) := by fun_prop
  rw [fourier_eq_integral,differenceLaw,integral_map hSub.aemeasurable (phase_measurable ξ).aestronglyMeasurable]
  have h (x : V×V) : phase ξ (x.1-x.2)=phase ξ x.1 * conj (phase ξ x.2) := by
    rw [sub_eq_add_neg]
    simp only [phase,inner_add_left,inner_neg_left,←Complex.exp_conj,←Complex.exp_add]
    congr 1
    push_cast
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.conj_ofNat]
    ring
  simp_rw [h]
  have hConj : (∫ x,conj (phase ξ x) ∂ν)=conj (∫ x,phase ξ x ∂ν) :=
    Complex.conjLIE.toLinearIsometry.integral_comp_comm (μ:=ν) (phase ξ)
  calc
    _ = (∫ x,phase ξ x ∂ν)*(∫ x,conj (phase ξ x) ∂ν) :=
      integral_prod_mul (μ:=ν) (ν:=ν) (phase ξ) (fun x=>conj (phase ξ x))
    _ = _ := by rw [hConj,Complex.mul_conj,Complex.sq_norm,fourier_eq_integral]

theorem fourier_even_collision (ν : Measure V) [IsProbabilityMeasure ν] (m : ℕ) (ξ : V) :
    fourier (differenceLaw (convolutionPower ν m)) ξ=(‖fourier ν ξ‖^(2*m):ℝ) := by
  letI := convolutionPower_probability ν m
  rw [fourier_differenceLaw,fourier_convolutionPower,norm_pow,← pow_mul,mul_comm m 2]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem phase_smul_swap (t : ℝ) (u v : V) :
    phase (t • u) v=phase (t • v) u := by
  simp only [phase,real_inner_smul_right,real_inner_comm v u]

theorem fourier_cross_average (ξ ν : Measure V) [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
    (t : ℝ) :
    (∫ x,fourier ν (t • x) ∂ξ)=(∫ y,fourier ξ (t • y) ∂ν) := by
  let F (x y : V) := phase (t • x) y
  have hm : Continuous (Function.uncurry F) := by unfold Function.uncurry F phase; fun_prop
  have hi : Integrable (Function.uncurry F) (ξ.prod ν) :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ (fun xy=>(phase_norm (t • xy.1) xy.2).le))
  simp only [fourier_eq_integral]
  have e := integral_integral_swap hi
  change (∫ x,(∫ y,F x y ∂ν) ∂ξ)=(∫ y,(∫ x,F y x ∂ξ) ∂ν)
  simpa only [F,phase_smul_swap t] using e

theorem lowPass_even_moment_le
    (κ ν : Measure V) [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    (hκ : ∀ v : V,1≤‖v‖ → (∫ x,phase v x ∂κ)=0) (m : ℕ) {T : ℝ} (hT : 0<T) :
    (∫ x,‖fourier ν (T • x)‖^(2*m) ∂κ)≤
      (differenceLaw (convolutionPower ν m)).real (closedBall (0:V) T⁻¹) := by
  let νm := convolutionPower ν m
  letI : IsProbabilityMeasure νm := convolutionPower_probability ν m
  let σ := differenceLaw νm
  let g (y : V) := fourier κ (T • y)
  let F (x : V) := ‖fourier ν (T • x)‖^(2*m)
  have eF (x : V) : (F x:ℂ)=fourier σ (T • x) := (fourier_even_collision ν m (T • x)).symm
  have e : Complex.ofReal (∫ x,F x ∂κ)=∫ y,g y ∂σ := by
    calc
      _ = ∫ x,(F x:ℂ) ∂κ := (integral_ofReal (μ:=κ) (f:=F)).symm
      _ = _ := by
        simp_rw [eF]
        exact fourier_cross_average κ σ T
  have hG : Integrable g σ :=
    (integrable_const (1:ℝ)).mono' ((fourier_continuous κ).comp
      (continuous_const.smul continuous_id)).aestronglyMeasurable
      (ae_of_all _ (fun y=>fourier_norm_le_one _ _))
  have hCut (y : V) (hy : y∉closedBall (0:V) T⁻¹) : g y=0 := by
    dsimp only [g]
    rw [fourier_eq_integral]
    apply hκ
    rw [norm_smul,Real.norm_of_nonneg hT.le]
    have h : T⁻¹<‖y‖ := lt_of_not_ge (fun H=>hy (mem_closedBall_zero_iff.mpr H))
    exact (le_of_eq (mul_inv_cancel₀ hT.ne').symm).trans (mul_le_mul_of_nonneg_left h.le hT.le)
  have hI := norm_integral_le_integral_norm (μ:=σ) g
  have hConst : Integrable ((closedBall (0:V) T⁻¹).indicator (fun _=> (1:ℝ))) σ :=
    (integrable_const _).indicator measurableSet_closedBall
  have H (y : V) : ‖g y‖≤(closedBall (0:V) T⁻¹).indicator (fun _=> (1:ℝ)) y := by
    by_cases h : y∈closedBall (0:V) T⁻¹
    · rw [Set.indicator_of_mem h]
      exact fourier_norm_le_one _ _
    · rw [Set.indicator_of_notMem h,hCut y h,norm_zero]
  have U := hI.trans (integral_mono hG.norm hConst H)
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one] at U
  change (∫ x,F x ∂κ)≤_
  rw [← Complex.ofReal_re (∫ x,F x ∂κ),e]
  exact (Complex.re_le_norm _).trans U

#print axioms fourier_even_collision
#print axioms fourier_cross_average
#print axioms lowPass_even_moment_le
end PeakFlat.FourierCollision
