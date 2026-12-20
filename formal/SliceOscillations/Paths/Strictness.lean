import SliceOscillations.Paths.Comparison

/-! Strict increase in any single fixed coordinate makes both optimizing
laws unique. The shift need not be invertible. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Paths.Strictness

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Tracks Distribution Visits.LocalControl Stationary Comparison

variable {x : Torus} {y : ℝ} {μ : Measure Space} [IsProbabilityMeasure μ]
  {F : Space → ℝ} {k : ℕ}

theorem minimum (h : Admissible (e x) y) (u : On (Order.actual x y) μ)
    (m : Measurable F) (b : Increasing F) (l : Integrable F lower) (a : Integrable F upper)
    (s : Strict F k) : (∫ p, F p ∂μ) = (∫ p, F p ∂lower) ↔ μ = lower := by
  refine ⟨fun e => ?_,fun t => by rw [t]⟩
  have g := (bottom u.1).integrable_comp_of_integrable l
  have i := (Comparison.range h u m b l a).1
  have eq := (integral_eq_iff_of_ae_le g i (compares h u b).1).mp
    ((integrate (bottom u.1) m).trans e.symm)
  have w : ∀ᵐ p ∂μ, Score.value p = 0 := by
    rw [← (Stationary.step u.1 k).map_eq]
    refine (ae_map_iff (continuous_move k).measurable.aemeasurable
      (measurableSet_eq_fun Score.value_meas measurable_const)).mpr ?_
    filter_upwards [eq,u.2] with p t r
    have z := Order.under h r
    have d := (bracket z).1
    exact le_antisymm (le_of_not_gt fun j => (s _ _ d j).ne t) (z k).1
  apply (Unique.minimum h u).mp
  exact (integral_congr_ae (f := Score.value) (g := fun _ => (0:ℝ)) w).trans
    (integral_zero _ _)

theorem maximum (h : Admissible (e x) y) (u : On (Order.actual x y) μ)
    (m : Measurable F) (b : Increasing F) (l : Integrable F lower) (a : Integrable F upper)
    (s : Strict F k) : (∫ p, F p ∂μ) = (∫ p, F p ∂upper) ↔ μ = upper := by
  refine ⟨fun e => ?_,fun t => by rw [t]⟩
  have g := (top u.1).integrable_comp_of_integrable a
  have i := (Comparison.range h u m b l a).1
  have eq := (integral_eq_iff_of_ae_le i g (compares h u b).2).mp
    (e.trans (integrate (top u.1) m).symm)
  have w : ∀ᵐ p ∂μ, Score.value p = Score.roof p := by
    rw [← (Stationary.step u.1 k).map_eq]
    refine (ae_map_iff (continuous_move k).measurable.aemeasurable
      (measurableSet_eq_fun Score.value_meas Score.roof_meas)).mpr ?_
    filter_upwards [eq,u.2] with p t r
    have z := Order.under h r
    have d := (bracket z).2
    exact le_antisymm (z k).2 (le_of_not_gt fun j => (s _ _ d j).ne t)
  apply (Unique.maximum h u).mp
  exact (integral_congr_ae (f := Score.value) (g := Score.roof) w).trans (Score.roof_mean u.1)

end SliceOscillations.Paths.Strictness
