import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace ConditionalPowers.OriginalOrderedOutput
variable {Z Y U V:Type*} [MeasurableSpace Z] [MeasurableSpace Y] [MeasurableSpace U] [MeasurableSpace V]
/-- Add the next independent vertex with its actual star output.
The vertical output law can depend on the entire old configuration,
not only on the old edge values. No common density and no independence
of the new outputs from the old outputs is assumed. -/
theorem extend (μ:Measure Z) (ν:Measure Y) [SFinite ν] (base:Measure U) (η:Measure V) [SFinite η]
    (F:Z→U) (G:Z×Y→V) (hF:Measurable F) (hG:Measurable G) (old:μ.map F≪base)
    (star:∀ᵐ z ∂μ,ν.map (fun y=>G (z,y))≪η):
    (μ.prod ν).map (fun p=>(F p.1,G p))≪base.prod η:=by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA zero
  have sectionNull:∀ᵐ u ∂base,η (Prod.mk u ⁻¹' A)=0:=(Measure.measure_prod_null hA).mp zero
  have oldNull:∀ᵐ z ∂μ,η (Prod.mk (F z) ⁻¹' A)=0:=ae_of_ae_map hF.aemeasurable (sectionNull.filter_mono old.ae_le)
  let H:=fun p:Z×Y=>(F p.1,G p)
  have mH:Measurable H:=(hF.comp measurable_fst).prodMk hG
  rw [Measure.map_apply mH hA]
  apply Measure.measure_prod_null_of_ae_null (hA.preimage mH)
  filter_upwards [star,oldNull] with z hb hz
  have z0:=hb hz
  have hm : Measurable (fun y:Y => G (z,y)) := hG.comp (measurable_const.prodMk measurable_id)
  have ms : MeasurableSet (Prod.mk (F z) ⁻¹' A) := hA.preimage measurable_prodMk_left
  rw [Measure.map_apply hm ms] at z0
  exact z0
/-- Under the original finite product laws the enlarged vector has its
actual Radon–Nikodym density against the product volume. -/
theorem density (μ:Measure Z) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν] (base:Measure U) (η:Measure V)
    [SigmaFinite base] [SigmaFinite η] (F:Z→U) (G:Z×Y→V) (hF:Measurable F) (hG:Measurable G)
    (old:μ.map F≪base) (star:∀ᵐ z ∂μ,ν.map (fun y=>G (z,y))≪η):
    ∃ f:U×V→ℝ≥0∞,Measurable f ∧ (μ.prod ν).map (fun p=>(F p.1,G p))=(base.prod η).withDensity f:=by
  let τ:=(μ.prod ν).map (fun p=>(F p.1,G p))
  exact ⟨τ.rnDeriv (base.prod η),Measure.measurable_rnDeriv _ _,(Measure.withDensity_rnDeriv_eq τ (base.prod η) (extend μ ν base η F G hF hG old star)).symm⟩
#print axioms extend
#print axioms density
end ConditionalPowers.OriginalOrderedOutput
