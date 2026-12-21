import CutOverlaps.OddsBound

/-! Finite sums for the restriction of a measure and
its one-dimensional distribution functions. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Odds
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω)

theorem sum_rule (f : Ω → ℝ) :
    ∫ x in C, f x ∂μ = ∑ x, weight μ C x*f x := by
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun _ _ => smul_eq_mul _ _

theorem sum_rule_one : ∑ x, weight μ C x = μ.real C := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    (sum_rule μ C (fun _ => 1)).symm

omit [MeasurableSingletonClass Ω] [Fintype Ω] [IsFiniteMeasure μ] in
theorem weight_nn (x : Ω) : 0 ≤ weight μ C x := measureReal_nonneg

theorem event (A : Set Ω) :
    μ.real (C ∩ A) = ∑ x ∈ univ.filter (fun x => x ∈ A), weight μ C x := by
  have h := sum_rule μ C (A.indicator fun _ => 1)
  rw [integral_indicator (Set.toFinite A).measurableSet,setIntegral_const,
    smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply
      (Set.toFinite A).measurableSet,Set.inter_comm A C] at h
  rw [sum_filter]
  refine h.trans (sum_congr rfl fun x _ => ?_)
  simp [Set.indicator]

theorem cdf_expr (U : Ω → ℝ) (b : Bool) (t : ℝ) :
    cdf μ C U b t = ∑ x ∈ univ.filter (fun x => before b (U x) t), weight μ C x :=
  event μ C _

theorem eligible (U : Ω → ℝ) {b : Bool} {u : ℝ} (ok : before b 0 u) (x : Ω) :
    ∑ y ∈ univ.filter (fun y => U y ≤ U x), weight μ C y ≤ cdf μ C U b (U x+u) := by
  rw [cdf_expr]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => weight_nn μ C y)
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h := (mem_filter.mp hy).2
  cases b
  · rw [opened] at ok ⊢
    linarith only [h,ok]
  rw [closed] at ok ⊢
  linarith only [h,ok]

end CutOverlaps.Dictionary.Odds
