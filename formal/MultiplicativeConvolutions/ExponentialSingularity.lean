import MultiplicativeConvolutions.ExponentialTransport
/-! Coordinate exponential maps null sets to null sets and hence also transports singularity. -/
noncomputable section
namespace MultiplicativeConvolutions.ExponentialSingularity
open Set MeasureTheory
open MultiplicativeConvolutions.ExponentialTransport MultiplicativeConvolutions.EuclideanKernelProjection
variable {J : Type*} [Fintype J]
theorem map_exp_singular {μ : Measure (EuclideanSpace ℝ J)} (h : μ ⟂ₘ volume) :
    μ.map (coordApply Real.exp) ⟂ₘ volume:=by
  obtain ⟨s,hs,hm,hz⟩:=h
  let f:=coordApply (J:=J) Real.exp
  let e:EuclideanSpace ℝ J≃L[ℝ](J→ℝ):=coords.toContinuousLinearEquiv
  have hd : Differentiable ℝ f:=by
    intro x
    apply e.symm.differentiableAt.comp x
    apply differentiableAt_pi.mpr
    intro i
    exact Real.differentiableAt_exp.comp x ((ContinuousLinearMap.proj i : (J→ℝ)→L[ℝ]ℝ).differentiableAt.comp x e.differentiableAt)
  have hv:=addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd.differentiableOn hz
  let N:=toMeasurable volume (f '' sᶜ)
  have hN : MeasurableSet N:=measurableSet_toMeasurable _ _
  refine ⟨Nᶜ,hN.compl,?_,by rw [compl_compl];exact (measure_toMeasurable _).trans hv⟩
  rw [Measure.map_apply coordExp_continuous.measurable hN.compl]
  apply measure_mono_null _ hm
  intro x hx
  by_contra hxs
  exact hx (subset_toMeasurable volume _ ⟨x,hxs,rfl⟩)
end MultiplicativeConvolutions.ExponentialSingularity
