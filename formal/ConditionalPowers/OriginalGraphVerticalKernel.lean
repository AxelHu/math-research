import ConditionalPowers.OriginalGraphBasePosterior
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ProbabilityTheory
namespace ConditionalPowers.OriginalGraphVerticalKernel
variable {X Y V:Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace V] [MeasurableSpace.CountableOrCountablyGenerated X V]
/-- A single jointly measurable version of the star disintegrations. For each fixed old tuple it is the true regular conditional of the fresh vertex given its new edges; no measurability of arbitrarily chosen pointwise disintegrations is assumed. -/
theorem family (ν:Measure Y) [IsProbabilityMeasure ν] (g:X×Y→V) (mg:Measurable g):
    ∃ K:Kernel (X×V) Y,IsMarkovKernel K ∧ ∀ x:X,
      (ν.map (fun y=>g (x,y))) ⊗ₘ (Kernel.sectR K x)=ν.map (fun y=>(g (x,y),y)) ∧
      ∀ᵐ v ∂ν.map (fun y=>g (x,y)),K (x,v)=condDistrib id (fun y=>g (x,y)) ν v:=by
  let T:=Kernel.const X ν
  let h:=fun z:X×Y=>(g z,z.2)
  let J:Kernel X (V×Y):=(Kernel.id ×ₖ T).map h
  have mh:Measurable h:=mg.prodMk measurable_snd
  haveI:IsFiniteKernel J:=by dsimp only [J];infer_instance
  have read (x:X):J x=ν.map (fun y=>(g (x,y),y)):=by
    have mx:Measurable (fun y:Y=>(g (x,y),y)):=(mg.comp measurable_prodMk_left).prodMk measurable_id
    ext S hs
    rw [show J x=(Kernel.id ×ₖ T).map h x from rfl,Kernel.map_apply' _ mh _ hs,Kernel.id_prod_apply' _ _ (hs.preimage mh),Kernel.const_apply,
      Measure.map_apply mx hs]
    rfl
  have marginal (x:X):J.fst x=ν.map (fun y=>g (x,y)):=by
    have mx:Measurable (fun y:Y=>(g (x,y),y)):=(mg.comp measurable_prodMk_left).prodMk measurable_id
    rw [Kernel.fst_apply,read,Measure.map_map measurable_fst mx];rfl
  refine ⟨J.condKernel,inferInstance,?_⟩;intro x
  constructor
  · have eq:=congrArg (fun M:Kernel X (V×Y)=>M x) (J.disintegrate J.condKernel)
    change (J.fst ⊗ₖ J.condKernel) x=J x at eq
    rwa [Kernel.compProd_apply_eq_compProd_sectR,marginal,read] at eq
  · have gen:=J.condKernel_apply_eq_condKernel x
    have congrK (l m:Measure (V×Y)) [IsFiniteMeasure l] [IsFiniteMeasure m] (hh:l=m):l.condKernel=m.condKernel:=by subst m;rfl
    rw [marginal,congrK _ _ (read x)] at gen
    simpa only [condDistrib,id_eq] using gen
#print axioms family
end ConditionalPowers.OriginalGraphVerticalKernel
