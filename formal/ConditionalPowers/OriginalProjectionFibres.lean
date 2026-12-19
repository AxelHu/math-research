import ConditionalPowers.FibreMeasure
import ConditionalPowers.ConditionalKernel
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory ProbabilityTheory Function Filter
open scoped ENNReal
namespace ConditionalPowers.OriginalProjectionFibres
open FibreMeasure
variable {X E:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [SecondCountableTopology X] [Nonempty X]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [MeasurableEq E]
/-- One original compactly carried approximant gives positive image volume
and a lower bound on the essential fibre supremum in the output space's
own measure. No measurability assumption on the union Y is necessary. -/
theorem lower (μ:Measure X) [IsProbabilityMeasure μ] (f:X→E) (cf:Continuous f)
    (v:Measure E) (ac:μ.map f≪v) (Y C:Set X) (hc:IsCompact C) (sub:C⊆Y)
    (car:∀ᵐ x ∂μ,x∈C) (d:ℝ)
    (ed:∀ᵐ y ∂μ.map f, exactLocal (condDistrib id f μ y) d):
    0<v (f '' Y) ∧ ENNReal.ofReal d≤essSup (fun y=>dimH (Y∩f ⁻¹' {y})) v:=by
  haveI:IsProbabilityMeasure (μ.map f):=Measure.isProbabilityMeasure_map cf.measurable.aemeasurable
  have img:0<v (f '' C):=by
    apply pos_iff_ne_zero.mpr;intro hz
    have h:=ac hz
    rw [Measure.map_apply cf.measurable (hc.image cf).measurableSet] at h
    have one:μ (f ⁻¹' (f '' C))=1:=(mem_ae_iff_prob_eq_one (cf.measurable ((hc.image cf).measurableSet))).mp (car.mono fun x hx=>⟨x,hx,rfl⟩)
    simp [one] at h
  refine ⟨img.trans_le (measure_mono (Set.image_mono sub)),?_⟩
  have car':=ConditionalKernel.ae_condDistrib_of_address μ cf.measurable (fun _ x=>x∈C)
    (hc.measurableSet.preimage measurable_snd) car
  have mass:∀ᵐ y ∂μ.map f,ENNReal.ofReal d≤dimH (Y∩f ⁻¹' {y}):=by
    filter_upwards [car',ConditionalKernel.ae_condDistrib_fibre μ cf.measurable,ed] with y hy he hdim
    apply mass_lower _ hdim
    have c:∀ᵐ x ∂condDistrib id f μ y,x∈Y∩f ⁻¹' {y}:=(hy.and he).mono fun x hx=>⟨sub hx.1,hx.2⟩
    intro hz
    have one:(condDistrib id f μ y) univ≤(condDistrib id f μ y) (Y∩f ⁻¹' {y}):=measure_mono_ae (c.mono fun x hx _=>hx)
    simp [hz] at one
  calc
    _=essSup (fun _:E=>ENNReal.ofReal d) (μ.map f):=(essSup_const _ (NeZero.ne _)).symm
    _≤_:=essSup_mono_ae mass
    _≤_:=essSup_mono_measure ac
#print axioms lower
end ConditionalPowers.OriginalProjectionFibres
