import PeakFlat.CenteredTaylor
import Mathlib.Tactic

/-! Center the genuine bounded probability law by its Bochner mean.
The centered law has zero projected means, remains bounded, and
preserves every Fourier modulus. -/
noncomputable section
namespace PeakFlat.CenteredLaw
open MeasureTheory Measure Set Metric Real
open LowPassSchwartz ActualFourierLaw CenteredTaylor
open scoped RealInnerProductSpace ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def mean (ν : Measure V) : V := ∫ x,x ∂ν

def centeredLaw (ν : Measure V) : Measure V := ν.map (fun x=>x-mean ν)

instance centeredLaw_probability (ν : Measure V) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (centeredLaw ν) :=
  isProbabilityMeasure_map (by
    exact (show Measurable (fun x : V=>x-mean ν) from by fun_prop).aemeasurable)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
theorem mean_norm_le (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (h : ∀ᵐ x ∂ν,‖x‖≤R) : ‖mean ν‖≤R := by
  have H := norm_integral_le_of_norm_le_const (μ:=ν) (f:=id) (C:=R) h
  simpa only [probReal_univ,mul_one] using H

omit [FiniteDimensional ℝ V] in
theorem centered_ae_bounded (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (h : ∀ᵐ x ∂ν,‖x‖≤R) : ∀ᵐ x ∂centeredLaw ν,‖x‖≤2*R := by
  unfold centeredLaw
  have H : Measurable (fun x : V=>x-mean ν) := by fun_prop
  rw [ae_map_iff H.aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet]
  exact h.mono (fun x hx=>(norm_sub_le _ _).trans (by linarith only [hx,mean_norm_le ν h]))

theorem centered_phase_mean_zero (ν : Measure V) [IsProbabilityMeasure ν]
    {R : ℝ} (h : ∀ᵐ x ∂ν,‖x‖≤R) (u : V) :
    (∫ x,phaseArg u x ∂centeredLaw ν)=0 := by
  have hId : Integrable (id:V→V) ν :=
    (integrable_const R).mono' (by fun_prop) h
  have hTr : Integrable (fun x=>x-mean ν) ν := hId.sub (integrable_const _)
  have hMap : Measurable (fun x : V=>x-mean ν) := by fun_prop
  have hArg : Measurable (phaseArg u) := by unfold phaseArg; fun_prop
  rw [centeredLaw,integral_map hMap.aemeasurable hArg.aestronglyMeasurable]
  let A := ((2*π:ℝ) • innerSL ℝ u)
  have e (x : V) : phaseArg u (x-mean ν)=A (x-mean ν) := by
    simp only [A,phaseArg,ContinuousLinearMap.smul_apply,smul_eq_mul,innerSL_apply_apply]
    rw [real_inner_comm]
  simp_rw [e]
  have hTr0 : (∫ x,x-mean ν ∂ν)=0 := by
    calc
      _ = (∫ x : V,x ∂ν)-(∫ _ : V,mean ν ∂ν) := integral_sub hId (integrable_const _)
      _ = _ := by rw [integral_const,probReal_univ,one_smul,mean,sub_self]
  rw [A.integral_comp_comm hTr,hTr0,map_zero]

theorem centered_modulus_same (ν : Measure V) [IsProbabilityMeasure ν] (u : V) :
    ‖fourier (centeredLaw ν) u‖=‖fourier ν u‖ := by
  have M : (fun x : V=>x-mean ν)=(fun x=>(ContinuousLinearMap.id ℝ V) x+(-mean ν)) := by
    funext x
    simp only [ContinuousLinearMap.id_apply,sub_eq_add_neg]
  rw [centeredLaw,M,fourier_affine,norm_mul,phase_norm,one_mul,ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply]

#print axioms centered_phase_mean_zero
#print axioms centered_modulus_same
end PeakFlat.CenteredLaw
