import ConditionalPowers.OriginalGraphVerticalKernel
import ConditionalPowers.OriginalGraphTower
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal ProbabilityTheory
namespace ConditionalPowers.OriginalGraphVerticalPosterior
variable {X Y U V:Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace U] [MeasurableSpace V]
/-- Conditioning the fresh vertex on all outputs and the old vertices gives precisely the same true star kernel as conditioning it on the old vertices and its own edge values. This is proved on the original product input using the pointwise graph of the new observation. -/
theorem identify (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν] (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g)
    (K:Kernel (X×V) Y) [IsMarkovKernel K] (star:∀ x:X,(ν.map (fun y=>g (x,y))) ⊗ₘ (Kernel.sectR K x)=ν.map (fun y=>(g (x,y),y))):
    let H:=fun z:X×Y=>(f z.1,g z)
    let T:=fun z:X×Y=>(H z,z.1)
    ∀ᵐ p ∂(μ.prod ν).map T,condDistrib Prod.snd T (μ.prod ν) p=K (p.2,p.1.2):=by
  intro H T
  let r:=fun p:(U×V)×X=>(p.2,p.1.2)
  have mr:Measurable r:=measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  let L:=K.comap r mr
  have mt:Measurable T:=((mf.comp measurable_fst).prodMk mg).prodMk measurable_fst
  have eq:(μ.prod ν).map (fun z=>(T z,z.2))=((μ.prod ν).map T) ⊗ₘ L:=by
    ext B mB
    have mm:Measurable (fun z:X×Y=>(T z,z.2)):=mt.prodMk measurable_snd
    have ker:Measurable (fun p:((U×V)×X)=>L p (Prod.mk p ⁻¹' B)):=Kernel.measurable_kernel_prodMk_left mB
    have kernelT:Measurable (fun p:X×Y=>L (T p) (Prod.mk (T p) ⁻¹' B)):=ker.comp mt
    rw [Measure.map_apply mm mB,Measure.prod_apply (mB.preimage mm),Measure.compProd_apply mB,lintegral_map ker mt,lintegral_prod _ kernelT.aemeasurable]
    refine lintegral_congr fun x=>?_
    let G:=fun z:V×Y=>(((f x,z.1),x),z.2)
    have mG:Measurable G:=((measurable_const.prodMk measurable_fst).prodMk measurable_const).prodMk measurable_snd
    let S:=G ⁻¹' B
    have mS:MeasurableSet S:=mB.preimage mG
    have gx:Measurable (fun y:Y=>g (x,y)):=mg.comp measurable_prodMk_left
    have obs:Measurable (fun y:Y=>(g (x,y),y)):=gx.prodMk measurable_id
    have e:=congrArg (fun M:Measure (V×Y)=>M S) (star x)
    change ((ν.map (fun y=>g (x,y))) ⊗ₘ (Kernel.sectR K x)) S=(ν.map (fun y=>(g (x,y),y))) S at e
    rw [Measure.map_apply obs mS,Measure.compProd_apply mS,lintegral_map (Kernel.measurable_kernel_prodMk_left mS) gx] at e
    exact e.symm
  exact condDistrib_ae_eq_of_measure_eq_compProd (μ:=μ.prod ν) T measurable_snd.aemeasurable eq
#print axioms identify
end ConditionalPowers.OriginalGraphVerticalPosterior
