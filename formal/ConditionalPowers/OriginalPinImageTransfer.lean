import ConditionalPowers.ConditionalKernel
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory
namespace ConditionalPowers.OriginalPinImageTransfer
/-- A pinwise assertion need not be known Borel: disintegrate the address measure and use an actual address over almost every geometric pin. Works without injectivity, any choice of inverse, or a Borel space of charts/conditional-dimension witnesses. -/
theorem image {A P:Type*} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace P] [MeasurableEq P]
    (ν:Measure A) [IsFiniteMeasure ν] (F:A→P) (mF:Measurable F) (Q:P→Prop) (h:∀ᵐ a ∂ν,Q (F a)):
    ∀ᵐ p ∂ν.map F,Q p:=by
  have cond:∀ᵐ p ∂ν.map F,∀ᵐ a ∂condDistrib id F ν p,Q (F a):=by
    apply Measure.ae_ae_of_ae_comp
    simpa only [condDistrib_comp_map mF.aemeasurable measurable_id.aemeasurable,Measure.map_id] using h
  filter_upwards [cond,ConditionalKernel.ae_condDistrib_fibre ν mF] with p good fibre
  obtain ⟨a,ha,hp⟩:=(good.and fibre).exists
  exact hp ▸ ha
#print axioms image
end ConditionalPowers.OriginalPinImageTransfer
