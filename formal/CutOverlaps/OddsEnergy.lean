import CutOverlaps.OddsArea

/-! Integrating the ordered tail gives half the two-draw
distance, even when the restriction is not normalised. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Odds
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω) (U : Ω → ℝ) (b : Bool)

omit [MeasurableSingletonClass Ω] [Fintype Ω] [IsFiniteMeasure μ] in
theorem gap_eq (x y u : ℝ) :
    mark b (y-x) u = if before b 0 u ∧ ¬before b y (x+u) then 1 else 0 := by
  have iff : u ∈ (if b then Set.Ico 0 (y-x) else Set.Ioc 0 (y-x)) ↔
      before b 0 u ∧ ¬before b y (x+u) := by
    cases b <;> simp <;> intro h <;> constructor <;> intro g <;> linarith
  simp only [mark,Set.indicator,iff]

theorem total_tail :
    2*(∫ u, tail μ C U b u) = spread μ C U := by
  rw [area_sum,two_mul,spread]
  simp_rw [sum_rule μ C,Real.dist_eq,mul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rcases le_total (U x) (U y) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem deficit_eq {u : ℝ} (hit : before b 0 u) :
    deficit (weight μ C) (fun x => cdf μ C U b (U x+u)) (μ.real C) =
      tail μ C U b u := by
  refine sum_congr rfl fun x _ => congrArg (weight μ C x * ·) ?_
  dsimp only
  rw [cdf_expr,sum_filter,←sum_rule_one μ C,←sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [gap_eq]
  by_cases h : before b (U y) (U x+u) <;> simp [hit,h]

omit [MeasurableSingletonClass Ω] [Fintype Ω] [IsFiniteMeasure μ] in
theorem neg_invariant : spread μ C (-U) = spread μ C U := by
  simp only [spread,Pi.neg_apply,dist_neg_neg]

end CutOverlaps.Dictionary.Odds
