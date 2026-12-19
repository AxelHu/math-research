import MultiplicativeConvolutions.NonAffineSlopeVariation
import MultiplicativeConvolutions.EuclideanKernelProjection
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Function.Jacobian

/-! Coordinatewise exponential preserves absolute continuity in Euclidean space; its logarithmic left inverse is differentiable on the positive orthant, not at points on its boundary. -/
noncomputable section
namespace MultiplicativeConvolutions.ExponentialTransport
open Set MeasureTheory Filter Topology
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.NonAffineSlopeVariation
variable {J : Type*} [Fintype J]
def coordApply (f : ℝ→ℝ) (x : EuclideanSpace ℝ J):EuclideanSpace ℝ J:=coords.symm (fun i=>f (coords x i))
def positive : Set (EuclideanSpace ℝ J):={x | ∀ i,0<coords x i}
theorem log_nonAffine : NonAffine (Ioi 0) Real.log:=by
  rintro ⟨a,b,h⟩
  have hd (x : ℝ) (hx : 0<x) : x⁻¹=a:=by
    have he : Real.log =ᶠ[𝓝 x] (fun z=>a*z+b):=h.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx)
    have hz:=he.deriv_eq
    have hg : HasDerivAt (fun z : ℝ=>a*z+b) a x:=by simpa using (((hasDerivAt_id x).const_mul a).add_const b)
    rw [←Real.deriv_log x];exact hz.trans hg.deriv
  have h1:=hd 1 (by norm_num)
  have h2:=hd 2 (by norm_num)
  norm_num at h1 h2
  linarith
theorem coordExp_continuous : Continuous (coordApply (J:=J) Real.exp):=by
  let e:EuclideanSpace ℝ J≃L[ℝ](J→ℝ):=coords.toContinuousLinearEquiv
  exact e.symm.continuous.comp (continuous_pi (fun i=>Real.continuous_exp.comp ((continuous_apply i).comp e.continuous)))
theorem exp_preimage_null {S : Set (EuclideanSpace ℝ J)} (hS : volume S=0) :
    volume ((coordApply Real.exp) ⁻¹' S)=0:=by
  let e:EuclideanSpace ℝ J≃L[ℝ](J→ℝ):=coords.toContinuousLinearEquiv
  have hd : DifferentiableOn ℝ (coordApply Real.log) (S∩positive):=by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply e.symm.differentiableAt.comp x
    apply differentiableAt_pi.mpr
    intro i
    exact (Real.differentiableAt_log (hx.2 i).ne').comp x ((ContinuousLinearMap.proj i).differentiableAt.comp x e.differentiableAt)
  have hz:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd (measure_mono_null inter_subset_left hS)
  apply measure_mono_null _ hz
  intro x hx
  refine ⟨coordApply Real.exp x,⟨hx,fun i=>Real.exp_pos _⟩,?_⟩
  apply coords.injective
  funext i
  exact Real.log_exp _
theorem map_exp_ac {μ : Measure (EuclideanSpace ℝ J)} (h : μ≪volume) : μ.map (coordApply Real.exp)≪volume:=by
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hz
  rw [Measure.map_apply coordExp_continuous.measurable hS]
  exact h (exp_preimage_null hz)
end MultiplicativeConvolutions.ExponentialTransport
