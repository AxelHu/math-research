import ConditionalPowers.CodedSubmeasure
import ConditionalPowers.WholeChildSelection
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Finset
open scoped Classical
namespace ConditionalPowers.CylinderBallRounding
variable {X Z Y V : Type*} [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private theorem tri {D:Type*} [NormedAddCommGroup D] (a b c:D) : ‖a-c‖≤‖a-b‖+‖b-c‖ := by simpa only [dist_eq_norm] using dist_triangle a b c

/-- One rounding works simultaneously for all target maps, all target
balls, and any representatives/continuations chosen after the rounding.
It even controls the union of all words that admit some such hit. -/
theorem balls (μ : Measure X) [IsProbabilityMeasure μ] (f : X→Z) (hf:Measurable f)
    (τ : Measure Z) [IsFiniteMeasure τ] (hτ : τ≤μ.map f)
    (W:X→V) (hW:Measurable W) (b:V→Z) (ε:ℝ) (hb:∀ x,‖f x-b (W x)‖≤ε) :
    ∃ bad : Finset V, μ.real (W ⁻¹' (bad:Set V))≤2*(1-τ.real univ) ∧
      ∀ (P:Z→L[ℝ] Y) (y:Y) (r:ℝ) (hit:Finset V),
      (∀ w∈hit,w∉bad ∧ ∃ v:Z,‖v-b w‖≤ε ∧ ‖P v-y‖≤r) →
      μ.real (W ⁻¹' (hit:Set V))≤2*(τ.map P).real (closedBall y (r+2*‖P‖*ε)) := by
  classical
  obtain ⟨ν,inst,hdom,he,hun⟩ := CodedSubmeasure.lift μ f hf τ hτ
  letI := inst
  obtain ⟨bad,hbad,H⟩ := WholeChildSelection.select μ ν hdom W hW
  refine ⟨bad,by rwa [←hun],?_⟩
  intro P y r hit hh
  let B := closedBall y (r+2*‖P‖*ε)
  have hme : Measurable (P ∘ f) := P.continuous.measurable.comp hf
  have heB : (τ.map P).real B=ν.real ((P ∘ f) ⁻¹' B) := by
    simp only [←he,measureReal_def,Measure.map_map P.continuous.measurable hf,
      Measure.map_apply hme isClosed_closedBall.measurableSet,B]
  rw [show closedBall y (r+2*‖P‖*ε)=B from rfl,heB]
  apply H hit _ (fun w hw=>(hh w hw).1)
  intro x hx
  obtain ⟨v,hv,hvy⟩ := (hh (W x) hx).2
  have hv' : ‖b (W x)-v‖≤ε := (norm_sub_rev _ _).le.trans hv
  have hdist : ‖f x-v‖≤ε+ε :=
    (tri (f x) (b (W x)) v).trans (add_le_add (hb x) hv')
  change dist (P (f x)) y≤_
  rw [dist_eq_norm]
  calc
    _ ≤ ‖P (f x)-P v‖+‖P v-y‖ := tri _ _ _
    _ ≤ ‖P‖*(ε+ε)+r := add_le_add (by rw [←map_sub];exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))) hvy
    _ = _ := by ring
#print axioms balls
end ConditionalPowers.CylinderBallRounding
