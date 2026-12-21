import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Support

/-! Conversion from an eventual bound on individual balls to dimension.
No uniform starting scale, partition measurability or doubling is used. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The small-ball consequence of local dimension strictly greater than t.
Different centres can have completely different starting scales. -/
def LocalPower (ν : Measure X) (t : ℝ≥0) : Prop :=
  ∀ᵐ x ∂ν, ∃ n : ℕ, ∀ r : ℝ≥0∞, r ≤ ((n : ℝ≥0∞) + 1)⁻¹ →
    ν (closedEBall x r) ≤ r ^ (t : ℝ)

theorem LocalPower.ac {ν : Measure X} {t : ℝ≥0} (h : LocalPower ν t) :
    ν ≪ μH[(t : ℝ)] := by
  let E (n : ℕ) : Set X :=
    {x | ∀ r : ℝ≥0∞, r ≤ ((n : ℝ≥0∞) + 1)⁻¹ → ν (closedEBall x r) ≤ r ^ (t : ℝ)}
  have hpiece (n : ℕ) : ν.restrict (E n) ≤ μH[(t : ℝ)] := by
    refine Measure.le_hausdorffMeasure _ _ ((n : ℝ≥0∞) + 1)⁻¹
      (ENNReal.inv_pos.mpr (by finiteness)) ?_
    intro S hS
    refine (measure_mono (subset_closure (s := S))).trans ?_
    rw [Measure.restrict_apply isClosed_closure.measurableSet]
    by_cases hn : (closure S ∩ E n).Nonempty
    · obtain ⟨x, hxc, hx⟩ := hn
      refine (measure_mono ?_).trans (hx _ hS)
      intro z hz
      apply Metric.mem_closedEBall.mpr
      simpa only [Metric.ediam_closure] using
        Metric.edist_le_ediam_of_mem hz.1 hxc
    · rw [not_nonempty_iff_eq_empty.mp hn, measure_empty]
      exact zero_le _
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  have hn : ∀ᵐ x ∂ν, ∀ n, x ∉ A ∩ E n := by
    apply ae_all_iff.mpr
    intro n
    have hz := (hpiece n).absolutelyContinuous hzero
    rw [Measure.restrict_apply hA] at hz
    exact measure_eq_zero_iff_ae_notMem.mp hz
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hn, h] with x hx hgood
  obtain ⟨n, hn'⟩ := hgood
  exact fun hxA => hx n ⟨hxA, hn'⟩

variable [SecondCountableTopology X]

theorem LocalPower.le_support_dimH {ν : Measure X} [IsProbabilityMeasure ν]
    {t : ℝ≥0} (h : LocalPower ν t) :
    (t : ℝ≥0∞) ≤ dimH ν.support := by
  apply le_dimH_of_hausdorffMeasure_ne_zero
  intro hzero
  have hc := measure_add_measure_compl (μ := ν) (s := ν.support)
    Measure.isClosed_support.measurableSet
  rw [h.ac hzero, Measure.measure_compl_support, measure_univ, add_zero] at hc
  exact zero_ne_one hc

end ConformalFibres
