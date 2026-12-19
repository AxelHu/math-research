import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal MeasureTheory
namespace ConditionalPowers.OriginalExceptionalHull
/-- A matrix-chart remainder can be transported through a countable atlas
without losing either Borel measurability or its sharp dimension exponent. -/
theorem exists_hull {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (S:Set X) (n:ℕ)
    (bound:dimH S≤(n:ℝ≥0∞)):∃ B:Set X,S⊆B ∧ MeasurableSet B ∧ dimH B≤(n:ℝ≥0∞):=by
  let e:=fun j:ℕ=>(n:ℝ≥0)+(1:ℝ≥0)/(j+1)
  let B:=fun j:ℕ=>toMeasurable (μH[e j]) S
  have le (j:ℕ):S⊆B j:=subset_toMeasurable _ _
  have small (j:ℕ):μH[e j] (B j)=0:=by
    rw [show μH[e j] (B j)=μH[e j] S from measure_toMeasurable _]
    apply hausdorffMeasure_of_dimH_lt (bound.trans_lt ?_)
    exact_mod_cast (show (n:ℝ≥0)<e j from lt_add_of_pos_right _ (by positivity))
  refine ⟨⋂ j,B j,subset_iInter le,MeasurableSet.iInter (fun _=>measurableSet_toMeasurable _ _),?_⟩
  apply dimH_le;intro d top
  by_contra! lt
  have h:(n:ℝ≥0)<d:=by exact_mod_cast lt
  obtain ⟨j,hj⟩:=exists_nat_one_div_lt (tsub_pos_of_lt h)
  have he:e j<d:=by dsimp [e];rw [add_comm];exact (lt_tsub_iff_right.mp hj)
  have ub:dimH (⋂ j,B j)≤e j:=dimH_le_of_hausdorffMeasure_ne_top (by
    have z:μH[e j] (⋂ i,B i)=0:=measure_mono_null (iInter_subset B j) (small j)
    exact z.trans_ne ENNReal.zero_ne_top)
  have lb:=le_dimH_of_hausdorffMeasure_eq_top top
  exact (not_le_of_gt (show (e j:ℝ≥0∞)<d by exact_mod_cast he)) (lb.trans ub)
#print axioms exists_hull
end ConditionalPowers.OriginalExceptionalHull
