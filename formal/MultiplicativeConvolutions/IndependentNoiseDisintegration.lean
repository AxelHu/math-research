import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Measure.Prod

/-! Conditional independent noise disintegration. After conditioning on
the revealed calendar, the canonical observable is averaged against
its regular conditional law and the spare translation against the
independent pushed-forward noise law. -/
noncomputable section
namespace MultiplicativeConvolutions.IndependentNoiseDisintegration
open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

theorem lintegral_conditional_independent_noise
    {X L C V : Type*} [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace C]
    [MeasurableSpace V] [StandardBorelSpace V] [Nonempty V] [Add V] [MeasurableAdd₂ V]
    (μ : Measure X) (ρ : Measure C) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (label : X→L) (hl : Measurable label) (canon : X→V) (hc : Measurable canon)
    (noise : L×C→V) (hn : Measurable noise)
    (f : L×V→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (label z.1,canon z.1+noise (label z.1,z.2)) ∂(μ.prod ρ)) =
      ∫⁻ l,∫⁻ y,∫⁻ v, f (l,y+v) ∂(ρ.map (fun x=>noise (l,x)))
        ∂(condDistrib canon label μ l) ∂(μ.map label) := by
  let G (q : L×V) (x : C) := f (q.1,q.2+noise (q.1,x))
  have hG : Measurable (Function.uncurry G) := by
    exact hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add
        (hn.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  let H (q : L×V) := ∫⁻ x,G q x ∂ρ
  have hH : Measurable H := hG.lintegral_prod_right'
  have hPair : Measurable (fun z : X×C=>((label z.1,canon z.1),z.2)) :=
    ((hl.prodMk hc).comp measurable_fst).prodMk measurable_snd
  have hCalc (l : L) (y : V) :
      H (l,y) = ∫⁻ v,f (l,y+v) ∂(ρ.map (fun x=>noise (l,x))) := by
    have hfg : Measurable (fun v=>f (l,y+v)) :=
      hf.comp (measurable_const.prodMk (measurable_const.add measurable_id))
    exact (lintegral_map hfg (hn.comp measurable_prodMk_left)).symm
  calc
    _ = ∫⁻ x,H (label x,canon x) ∂μ := lintegral_prod _ (hG.comp hPair).aemeasurable
    _ = ∫⁻ q,H q ∂(μ.map (fun x=>(label x,canon x))) := (lintegral_map hH (hl.prodMk hc)).symm
    _ = ∫⁻ q,H q ∂((μ.map label) ⊗ₘ condDistrib canon label μ) := by
      rw [compProd_map_condDistrib hc.aemeasurable]
    _ = ∫⁻ l,∫⁻ y,H (l,y) ∂(condDistrib canon label μ l) ∂(μ.map label) :=
      Measure.lintegral_compProd hH
    _ = _ := lintegral_congr (fun l=>lintegral_congr (hCalc l))

end MultiplicativeConvolutions.IndependentNoiseDisintegration
