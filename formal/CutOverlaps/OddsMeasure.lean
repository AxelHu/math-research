import CutOverlaps.OddsUniform

/-! Every summand of the nonnegative contrast has
an integrable majorant supplied by the two tails. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Odds
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : Set Ω} {U V : Ω → ℝ}

theorem measurable (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω)
    (U : Ω → ℝ) (b : Bool) (z : ℝ) : Measurable (profile μ C U b z) := by
  have hc : Measurable (fun u => cdf μ C U b (z+u)) := by
    simp only [cdf_expr,sum_filter]
    refine Finset.measurable_sum _ fun y _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    cases b
    · simp only [opened]
      exact measurableSet_lt measurable_const (measurable_const.add measurable_id)
    simp only [closed]
    exact measurableSet_le measurable_const (measurable_const.add measurable_id)
  refine Measurable.ite ?_ (((measurable_const.sub hc).div hc).sqrt) measurable_const
  cases b
  · simp only [opened]
    exact measurableSet_lt measurable_const measurable_id
  simp only [closed]
  exact measurableSet_le measurable_const measurable_id

theorem flow_i (live : 0 < μ.real C) (ind : apart μ C U V) (b : Bool) (x : Ω) :
    Integrable (fun u => μ.real C * (weight μ C x * flow μ C U V b x u)) := by
  have hi := ((tail_i μ C U b).add (tail_i μ C V b)).const_mul (9:ℝ)
  apply hi.mono'
  · exact (measurable_const.mul (measurable_const.mul
      ((measurable μ C U b (U x)).mul (measurable μ C V b (V x))))).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun u => ?_
  have nn (y) : 0 ≤ weight μ C y * flow μ C U V b y u :=
    mul_nonneg (weight_nn μ C y) (flow_nn ..)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg live.le (nn x))]
  have h := mul_le_mul_of_nonneg_left (single_le_sum (fun y _ => nn y) (mem_univ x)) live.le
  exact h.trans (by simpa using quadratic live ind b u 1)

theorem cost_i (live : 0 < μ.real C) (ind : apart μ C U V) (b : Bool) :
    Integrable (fun u => μ.real C * cost μ C U V b u) := by
  simp only [cost,mul_sum]
  exact integrable_finset_sum _ fun x _ => flow_i live ind b x

end CutOverlaps.Dictionary.Odds
