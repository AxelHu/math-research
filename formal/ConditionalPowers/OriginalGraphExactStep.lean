import ConditionalPowers.OriginalGraphInductionStep
import ConditionalPowers.OriginalGraphProductExact
import ConditionalPowers.OriginalGraphOutputChart
import ConditionalPowers.LocalObservationUpper
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped ProbabilityTheory NNReal
namespace ConditionalPowers.OriginalGraphExactStep
open FibreMeasure
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nonempty X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [StandardBorelSpace Y] [Nonempty Y] [SecondCountableTopology Y] [HasBesicovitchCovering (X×Y)]
/-- One genuine induction step, with the exact (not only lower) dimension of the non-product graph conditional. No conditional upper bound or joint-source exact dimension is assumed. -/
theorem append {k s:ℕ} {ι:Type*} [Countable ι] (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsProbabilityMeasure ν]
    (f:X→Fin k→ℝ) (g:X×Y→Fin s→ℝ) (mf:Measurable f) (mg:Measurable g)
    {a b:ℝ} (oldsource:exactLocal μ a) (newsource:exactLocal ν b) (large:(s:ℝ)<b)
    (old:μ.map f≪volume) (ed:∀ᵐ u ∂μ.map f,exactLocal (condDistrib id f μ u) (a-k))
    (star:∀ᵐ x ∂μ,ν.map (fun y=>g (x,y))≪volume ∧ ∀ᵐ v ∂ν.map (fun y=>g (x,y)),exactLocal (condDistrib id (fun y=>g (x,y)) ν v) (b-s))
    (U:ι→Set (X×Y)) (meas:∀ i,MeasurableSet (U i)) (full:∀ᵐ z ∂μ.prod ν,z∈⋃ i,U i)
    (lip:∀ i,∃ L:ℝ≥0,LipschitzOnWith L (fun z:X×Y=>(f z.1,g z)) (U i)):
    let H:=fun z:X×Y=>(f z.1,g z)
    let π:=μ.prod ν
    π.map H≪volume ∧ ∀ᵐ w ∂π.map H,exactLocal (condDistrib id H π w) (a+b-(k+s:ℕ)):=by
  classical
  intro H π
  obtain ⟨ac,low⟩:=OriginalGraphInductionStep.append μ ν volume volume f g mf mg (a-k) (b-s) (sub_pos.mpr large) old ed star
  have hH:Measurable H:=(mf.comp measurable_fst).prodMk mg
  have ac':π.map H≪volume:=ac
  let e:=OriginalGraphOutputChart.chart k s
  have ea:((π.map H).map e)≪volume:=by
    rw [←(OriginalGraphOutputChart.volume_chart k s).map_eq];exact ac'.map e.measurable
  obtain ee:=OriginalGraphProductExact.product μ ν oldsource newsource
  have up:=LocalObservationUpper.charted π id measurable_id H hH e U meas (by simpa using full)
    (fun i=>by obtain ⟨L,l⟩:=lip i; exact ⟨_,(OriginalGraphOutputChart.lip k s).comp_lipschitzOnWith l⟩) (by simpa using ee) (by simpa using ea)
  simp only [comp_id,Measure.map_id] at up
  refine ⟨ac',?_⟩
  filter_upwards [low,up] with w lw uw
  filter_upwards [lw,uw] with z lz uz
  apply tendsto_order.2
  refine ⟨fun c hc=>lz c (by push_cast at hc;linarith),uz⟩
#print axioms append
end ConditionalPowers.OriginalGraphExactStep
