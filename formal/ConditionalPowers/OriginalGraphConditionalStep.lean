import ConditionalPowers.OriginalGraphVerticalPosterior
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal ProbabilityTheory
namespace ConditionalPowers.OriginalGraphConditionalStep
variable {X Y U V:Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace U] [MeasurableSpace V]
/-- Factor the *actual* conditional law of all old and newly appended free vertices. Its first kernel is the reweighted old-vertex law; the second is the true star disintegration, evaluated at those vertices and the new edge values. -/
theorem factor (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν] (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g)
    (K:Kernel (X×V) Y) [IsMarkovKernel K] (star:∀ x:X,(ν.map (fun y=>g (x,y))) ⊗ₘ (Kernel.sectR K x)=ν.map (fun y=>(g (x,y),y))):
    let π:=μ.prod ν
    let H:=fun z:X×Y=>(f z.1,g z)
    let κ:=condDistrib Prod.fst H π
    ∀ᵐ w ∂π.map H,condDistrib id H π w=(κ w) ⊗ₘ (K.comap (fun x=>(x,w.2)) (measurable_id.prodMk measurable_const)):=by
  intro π H κ
  let T:=fun z:X×Y=>(H z,z.1)
  let D:=condDistrib Prod.snd T π
  have mH:Measurable H:=(mf.comp measurable_fst).prodMk mg
  have vertical:=OriginalGraphVerticalPosterior.identify μ ν f g mf mg K star
  change ∀ᵐ p ∂π.map T,D p=K (p.2,p.1.2) at vertical
  have eq:(π.map H) ⊗ₘ κ=π.map T:=compProd_map_condDistrib (X:=H) measurable_fst.aemeasurable
  rw [←eq] at vertical
  filter_upwards [OriginalGraphTower.pair π H Prod.fst Prod.snd mH measurable_fst measurable_snd,Measure.ae_ae_of_ae_compProd vertical] with w tower ident
  change condDistrib id H π w=(κ w) ⊗ₘ (Kernel.sectR D w) at tower
  exact tower.trans (Measure.compProd_congr ident)
omit [StandardBorelSpace Y] [Nonempty Y] in
/-- A jointly Borel true star property at old vertices and new values transfers to the true old marginal on almost every final output. -/
theorem transport (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν] (f:X→U) (g:X×Y→V) (mf:Measurable f) (mg:Measurable g)
    (S:Set (X×V)) (ms:MeasurableSet S) (ok:∀ᵐ x ∂μ,∀ᵐ v ∂ν.map (fun y=>g (x,y)),(x,v)∈S):
    let π:=μ.prod ν
    let H:=fun z:X×Y=>(f z.1,g z)
    ∀ᵐ w ∂π.map H,∀ᵐ x ∂condDistrib Prod.fst H π w,(x,w.2)∈S:=by
  intro π H
  let T:=fun z:X×Y=>(H z,z.1)
  have mt:Measurable T:=((mf.comp measurable_fst).prodMk mg).prodMk measurable_fst
  have near:∀ᵐ z ∂π,(z.1,g z)∈S:=by
    apply (Measure.ae_prod_iff_ae_ae (ms.preimage (measurable_fst.prodMk mg))).mpr
    filter_upwards [ok] with x hx
    exact ae_of_ae_map (mg.comp measurable_prodMk_left).aemeasurable hx
  have put:∀ᵐ p ∂π.map T,(p.2,p.1.2)∈S:=(ae_map_iff mt.aemeasurable (ms.preimage (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).mpr near
  have eq:(π.map H) ⊗ₘ (condDistrib Prod.fst H π)=π.map T:=compProd_map_condDistrib (X:=H) measurable_fst.aemeasurable
  rw [←eq] at put;exact Measure.ae_ae_of_ae_compProd put
#print axioms factor
#print axioms transport
end ConditionalPowers.OriginalGraphConditionalStep
