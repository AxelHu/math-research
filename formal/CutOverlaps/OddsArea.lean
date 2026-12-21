import CutOverlaps.OddsWindow

/-! Each ordered pair contributes the length of the
positive part of its gap. Open and closed threshold
answers give the same area. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Odds
open Narrow

def mark (b : Bool) (d : ℝ) :=
  (if b then Set.Ico 0 d else Set.Ioc 0 d).indicator (fun _ => (1:ℝ))

theorem mark_nn (b : Bool) (d u : ℝ) : 0 ≤ mark b d u :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem mark_i (b : Bool) (d : ℝ) : Integrable (mark b d) := by
  cases b
  · exact (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const measure_Ioc_lt_top.ne)
  exact (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const measure_Ico_lt_top.ne)

theorem area (b : Bool) (d : ℝ) :
    (∫ u, mark b d u) = max d 0 := by
  cases b
  · simp [mark,integral_indicator measurableSet_Ioc,Real.volume_real_Ioc]
  simp [mark,integral_indicator measurableSet_Ico,Real.volume_real_Ico]

variable {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (μ : Measure Ω) (C : Set Ω) (U : Ω → ℝ) (b : Bool)

def tail (u : ℝ) :=
  ∑ x, weight μ C x * ∑ y, weight μ C y * mark b (U y-U x) u

theorem tail_nn (u : ℝ) : 0 ≤ tail μ C U b u :=
  sum_nonneg fun x _ => mul_nonneg (weight_nn μ C x)
    (sum_nonneg fun y _ => mul_nonneg (weight_nn μ C y) (mark_nn b _ u))

theorem ray_i (x : Ω) : Integrable (fun u => ∑ y, weight μ C y * mark b (U y-U x) u) :=
  integrable_finset_sum _ fun y _ => (mark_i b (U y-U x)).const_mul _

theorem tail_i : Integrable (tail μ C U b) :=
  integrable_finset_sum _ fun x _ => (ray_i μ C U b x).const_mul _

theorem area_sum : (∫ u, tail μ C U b u) =
    ∑ x, weight μ C x * ∑ y, weight μ C y * max (U y-U x) 0 := by
  unfold tail
  rw [integral_finset_sum _ (fun x _ => (ray_i μ C U b x).const_mul _)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_const_mul,integral_finset_sum _ (fun y _ =>
    (mark_i b (U y-U x)).const_mul _)]
  simp_rw [integral_const_mul,area]

end CutOverlaps.Dictionary.Odds
