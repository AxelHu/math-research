import ConditionalPowers.OriginalGraphRelabel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal ProbabilityTheory
namespace ConditionalPowers.OriginalStarNormalize
open FibreMeasure
/-- Renormalizing a finite nonzero original source changes the output masses but NOT the actual conditional probability. The identity also holds vacuously for scale zero with respect to its output. -/
theorem posterior {X Y:Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] (μ:Measure X) [IsFiniteMeasure μ]
    (c:ℝ≥0) (f:X→Y) (mf:Measurable f):condDistrib id f (c • μ)=ᵐ[(c • μ).map f] condDistrib id f μ:=by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable mf measurable_id
  change ((c:ℝ≥0∞) • μ).map _=(((c:ℝ≥0∞) • μ).map f) ⊗ₘ _
  rw [Measure.map_smul,Measure.map_smul,Measure.compProd_smul_left,compProd_map_condDistrib measurable_id.aemeasurable]
theorem good {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    (μ:Measure X) [IsFiniteMeasure μ] (c:ℝ≥0) (f:X→Y) (mf:Measurable f) (η:Measure Y) {d:ℝ}
    (ac:μ.map f≪η) (ed:∀ᵐ y ∂μ.map f,exactLocal (condDistrib id f μ y) d):
    (c • μ).map f≪η ∧ ∀ᵐ y ∂(c • μ).map f,exactLocal (condDistrib id f (c • μ) y) d:=by
  have h:(c • μ).map f≪μ.map f:=by
    rw [Measure.map_smul];exact Measure.absolutelyContinuous_of_le_smul (le_refl _)
  refine ⟨h.trans ac,?_⟩
  filter_upwards [posterior μ c f mf,h.ae_le ed] with v hv hs
  rwa [hv]
#print axioms posterior
#print axioms good
end ConditionalPowers.OriginalStarNormalize
