import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function
namespace ConditionalPowers.OriginalProductAnalyticNull
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopologyEither X Y]
/-- The scalar analytic null-set input tensorizes on rectangular pin patches,
also for different pin laws. The witness may have zero mass: fix its second
coordinate once, then use the first nonzero section as the witness in each
of the remaining fibres. -/
theorem product (μ:Measure X) (ν:Measure Y) [SFinite ν] (D:Set X) (H:Set Y) (o:IsOpen D) (p:IsOpen H)
    (nx:∀ f:X→ℝ,AnalyticOnNhd ℝ f D → (∃ x∈D,f x≠0) → ∀ᵐ x ∂μ.restrict D,f x≠0)
    (ny:∀ g:Y→ℝ,AnalyticOnNhd ℝ g H → (∃ y∈H,g y≠0) → ∀ᵐ y ∂ν.restrict H,g y≠0)
    (f:X×Y→ℝ) (af:AnalyticOnNhd ℝ f (D×ˢH)) (w:∃ z∈D×ˢH,f z≠0):
    ∀ᵐ z ∂(μ.restrict D).prod (ν.restrict H),f z≠0:=by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hit⟩:=w
  have ax:AnalyticOnNhd ℝ (fun x=>f (x,y)) D:=fun a ha=>(af (a,y) ⟨ha,hy⟩).comp (f:=fun b:X=>(b,y)) (analyticAt_id.prod analyticAt_const)
  have ay (a:X) (ha:a∈D):AnalyticOnNhd ℝ (fun b=>f (a,b)) H:=fun b hb=>(af (a,b) ⟨ha,hb⟩).comp (f:=fun b:Y=>(a,b)) (analyticAt_const.prod analyticAt_id)
  let U:=(D×ˢH)∩f ⁻¹' ({0}:Set ℝ)ᶜ
  have m:MeasurableSet U:=(af.continuousOn.isOpen_inter_preimage (o.prod p) isClosed_singleton.isOpen_compl).measurableSet
  have ae:∀ᵐ a ∂μ.restrict D,∀ᵐ b ∂ν.restrict H,(a,b)∈U:=by
    filter_upwards [nx _ ax ⟨x,hx,hit⟩,ae_restrict_mem o.measurableSet] with a az ha
    filter_upwards [ny _ (ay a ha) ⟨y,hy,az⟩,ae_restrict_mem p.measurableSet] with b bz hb
    exact ⟨⟨ha,hb⟩,bz⟩
  exact ((Measure.ae_prod_mem_iff_ae_ae_mem m).mpr ae).mono (fun z hz=>hz.2)
#print axioms product
end ConditionalPowers.OriginalProductAnalyticNull
