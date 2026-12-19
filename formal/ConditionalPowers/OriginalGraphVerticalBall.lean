import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory
namespace ConditionalPowers.OriginalGraphVerticalBall
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
/-- For a restricted joint law, one contributing vertical point inside the ball suffices. No uniform upper bound centred at a preassigned point outside the true vertical fibre and no measurable selection are needed. -/
theorem bound (μ:Measure X) [SFinite μ] (K:Kernel X Y) [IsSFiniteKernel K] (S:Set (X×Y)) (ms:MeasurableSet S)
    (x:X) (y:Y) {r:ℝ} (c:ℝ≥0∞)
    (cap:∀ w∈S,K w.1 (ball w.2 (2*r))≤c):
    ((μ ⊗ₘ K).restrict S) (ball x r ×ˢ ball y r)≤c*μ (ball x r):=by
  classical
  let A:=ball x r
  let B:=ball y r
  let E:=(A×ˢB)∩S
  have ma:MeasurableSet A:=measurableSet_ball
  have mb:MeasurableSet B:=measurableSet_ball
  rw [Measure.restrict_apply (ma.prod mb),Measure.compProd_apply ((ma.prod mb).inter ms)]
  change (∫⁻ u,K u (Prod.mk u ⁻¹' E) ∂μ)≤_
  calc
    _≤∫⁻ u,A.indicator (fun _=>c) u ∂μ:=by
      refine lintegral_mono fun u=>?_
      by_cases hu:u∈A
      · rw [indicator_of_mem hu]
        by_cases hit:(Prod.mk u ⁻¹' E).Nonempty
        · obtain ⟨v,hv⟩:=hit
          have small:Prod.mk u ⁻¹' E⊆ball v (2*r):=by
            intro w hw
            exact (dist_triangle w y v).trans_lt (by have h1:=mem_ball.mp hw.1.2;have h2:=mem_ball.mp hv.1.2;rw [dist_comm y v];linarith)
          exact (measure_mono small).trans (cap (u,v) hv.2)
        · rw [not_nonempty_iff_eq_empty.mp hit];simp
      · have empty:Prod.mk u ⁻¹' E=∅:=eq_empty_iff_forall_notMem.mpr (fun v hv=>hu hv.1.1)
        rw [indicator_of_notMem hu,empty,measure_empty]
    _=c*μ A:=by rw [lintegral_indicator ma,lintegral_const,Measure.restrict_apply_univ]
#print axioms bound
end ConditionalPowers.OriginalGraphVerticalBall
