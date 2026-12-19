import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Tactic

/-! Mass distribution with the same constant for the diameter normalization
of Hausdorff measure. The carrier need not be measurable. -/
open Set MeasureTheory Measure Metric Filter Topology
open scoped ENNReal NNReal

namespace ConditionalPowers.AnalyticFrostman

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ν : Measure X} [IsFiniteMeasure ν] {C : ℝ} {p : ℝ≥0}

omit [BorelSpace X] in
theorem set_bound (hC : 0 < C)
    (cap : ∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ))
    (s : Set X) (fin : ediam s ≠ ∞) :
    ν s ≤ ENNReal.ofReal C * ediam s^(p : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  let d := (ediam s).toReal
  have dn : 0 ≤ d := ENNReal.toReal_nonneg
  have h : ν.real s ≤ C*d^(p : ℝ) := by
    have cont : Continuous (fun r : ℝ => C*r^(p : ℝ)) :=
      continuous_const.mul (Real.continuous_rpow_const p.2)
    refine ge_of_tendsto (cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi d))) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have lt : d < r := hr
    refine (measureReal_mono ?_).trans (cap x r (dn.trans_lt lt))
    intro y hy
    have le := ENNReal.toReal_mono fin (edist_le_ediam_of_mem hy hx)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at le
    exact mem_ball.mpr (le.trans_lt lt)
  have he := ENNReal.ofReal_le_ofReal h
  rw [ofReal_measureReal, ENNReal.ofReal_mul hC.le,
    ← ENNReal.ofReal_rpow_of_nonneg (p := (p : ℝ)) dn p.2] at he
  dsimp only [d] at he
  rw [ENNReal.ofReal_toReal fin] at he
  exact he

theorem domination (hC : 0 < C)
    (cap : ∀ z r, 0 < r → ν.real (ball z r) ≤ C * r^(p : ℝ)) :
    (ENNReal.ofReal C)⁻¹ • ν ≤ hausdorffMeasure (p : ℝ) := by
  refine le_hausdorffMeasure _ _ 1 (by norm_num) ?_
  intro s small
  rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  exact set_bound hC cap s (ne_top_of_le_ne_top ENNReal.one_ne_top small)

/-- The reciprocal cap constant bounds Hausdorff mass from below on
every carrier, including subsets defined only up to a null set. -/
theorem lower_mass {μ : Measure X} [IsProbabilityMeasure μ] (hC : 0 < C)
    (cap : ∀ z r, 0 < r → μ.real (ball z r) ≤ C * r^(p : ℝ))
    {s : Set X} (carry : ∀ᵐ x ∂μ, x ∈ s) :
    (ENNReal.ofReal C)⁻¹ ≤ hausdorffMeasure (p : ℝ) s := by
  have one : μ s = 1 := by
    apply le_antisymm prob_le_one
    rw [← measure_univ (μ := μ)]
    exact measure_mono_ae (carry.mono fun _ hx _ => hx)
  have bd := domination hC cap s
  rw [Measure.smul_apply, smul_eq_mul, one, mul_one] at bd
  exact bd

end ConditionalPowers.AnalyticFrostman
