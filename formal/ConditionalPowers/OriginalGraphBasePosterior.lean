import ConditionalPowers.OriginalGraphLawStep
import ConditionalPowers.ConditionalKernel
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal ProbabilityTheory
namespace ConditionalPowers.OriginalGraphBasePosterior
variable {X Y U V:Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
/-- The marginal of the old vertices after adjoining dependent edge values is absolutely continuous relative to the original conditional of the old observation. It is a theorem about the actual regular conditional distributions, not postulated Bayesian weights. -/
theorem posterior (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν] (n:Measure V) [SFinite n]
    (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g) (star:∀ᵐ x ∂μ,ν.map (fun y=>g (x,y))≪n):
    let H:=fun z:X×Y=>(f z.1,g z)
    ∀ᵐ w ∂(μ.prod ν).map H,condDistrib Prod.fst H (μ.prod ν) w≪condDistrib id f μ w.1:=by
  intro H
  let κ:=condDistrib id f μ
  let η:=Kernel.prodMkRight V κ
  let π:=μ.prod ν
  have mH:Measurable H:=(mf.comp measurable_fst).prodMk mg
  suffices joint:(π.map H) ⊗ₘ (condDistrib Prod.fst H π) ≪ ((μ.map f).prod n) ⊗ₘ η by
    exact joint.kernel_of_compProd
  rw [compProd_map_condDistrib (X:=H) (measurable_fst.aemeasurable: AEMeasurable (Prod.fst:X×Y→X) π)]
  refine Measure.AbsolutelyContinuous.mk ?_
  intro B mB zero
  have h0:=Measure.ae_ae_of_ae_compProd ((measure_eq_zero_iff_ae_notMem.mp zero))
  change ∀ᵐ w ∂(μ.map f).prod n,∀ᵐ x ∂κ w.1,(w,x)∉B at h0
  let bad:Set ((U×X)×V):=(fun z:((U×X)×V)=>((z.1.1,z.2),z.1.2)) ⁻¹' B
  have mbad:MeasurableSet bad:=mB.preimage (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst))
  have ms:MeasurableSet {q:U×X | n (Prod.mk q ⁻¹' bad)=0}:=measurableSet_eq_fun (measurable_measure_prodMk_left mbad) measurable_const
  have sw:∀ᵐ u ∂μ.map f,∀ᵐ x ∂κ u,n (Prod.mk (u,x) ⁻¹' bad)=0:=by
    filter_upwards [Measure.ae_ae_of_ae_prod h0] with u hu
    have mq:Measurable (fun z:V×X=>((u,z.1),z.2)):=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have h':∀ᵐ v ∂n,∀ᵐ x ∂κ u,((u,v),x)∉B:=hu
    have swapped:= (Measure.ae_ae_comm (p:=fun (v:V) (x:X)=>((u,v),x)∉B) (mB.compl.preimage mq)).mp h'
    exact swapped.mono fun x hx=>measure_eq_zero_iff_ae_notMem.mpr hx
  have dis:∀ᵐ w ∂(μ.map f) ⊗ₘ κ,n (Prod.mk w ⁻¹' bad)=0:=Measure.ae_compProd_of_ae_ae ms sw
  change ∀ᵐ w ∂(μ.map f) ⊗ₘ (condDistrib id f μ),n (Prod.mk w ⁻¹' bad)=0 at dis
  rw [compProd_map_condDistrib (X:=f) (measurable_id.aemeasurable:AEMeasurable (id:X→X) μ)] at dis
  have read:∀ᵐ x ∂μ,n (Prod.mk (f x,x) ⁻¹' bad)=0:=(ae_map_iff (mf.prodMk measurable_id).aemeasurable ms).mp dis
  rw [Measure.map_apply (mH.prodMk measurable_fst) mB]
  apply Measure.measure_prod_null_of_ae_null (mB.preimage (mH.prodMk measurable_fst))
  filter_upwards [read,star] with x hx ac
  have back:=ac hx
  have my:Measurable (fun y=>g (x,y)):=mg.comp measurable_prodMk_left
  rw [Measure.map_apply my (mbad.preimage measurable_prodMk_left)] at back
  exact back
#print axioms posterior
end ConditionalPowers.OriginalGraphBasePosterior
