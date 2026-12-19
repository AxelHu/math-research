import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic
noncomputable section
open ProbabilityTheory MeasureTheory Filter
open scoped ProbabilityTheory
namespace ConditionalPowers.OriginalGraphTower
variable {Ω X Y U:Type*} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace U]
/-- The conditional distribution of a pair is its true conditional base composed with the additionally conditioned vertical kernel; no independence of those two fibres is claimed. -/
theorem pair (μ:Measure Ω) [IsFiniteMeasure μ] (F:Ω→U) (A:Ω→X) (B:Ω→Y)
    (mf:Measurable F) (ma:Measurable A) (mb:Measurable B):
    let κ:=condDistrib A F μ
    let η:=condDistrib B (fun z=>(F z,A z)) μ
    ∀ᵐ u ∂μ.map F,condDistrib (fun z=>(A z,B z)) F μ u=(κ u) ⊗ₘ (Kernel.sectR η u):=by
  intro κ η
  have eq:μ.map (fun z=>(F z,(A z,B z)))=(μ.map F) ⊗ₘ (κ ⊗ₖ η):=by
    rw [←Measure.compProd_assoc',show (μ.map F) ⊗ₘ κ=μ.map (fun z=>(F z,A z)) from compProd_map_condDistrib ma.aemeasurable,
      show (μ.map (fun z=>(F z,A z))) ⊗ₘ η=μ.map (fun z=>((F z,A z),B z)) from compProd_map_condDistrib mb.aemeasurable,
      Measure.map_map MeasurableEquiv.prodAssoc.measurable ((mf.prodMk ma).prodMk mb)];rfl
  have q:=condDistrib_ae_eq_of_measure_eq_compProd (μ:=μ) F (ma.prodMk mb).aemeasurable eq
  filter_upwards [q] with u hu
  rw [hu,Kernel.compProd_apply_eq_compProd_sectR]
#print axioms pair
end ConditionalPowers.OriginalGraphTower
