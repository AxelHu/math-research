import ChainDynamics.Transfer
import ChainDynamics.Balance
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Along uncrossing, the transferred mass is exactly the probability
of incomparability. The sum of all transfers is controlled by the initial
rank distribution. No topological structure on the lattice is required. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset Filter Topology
open scoped ENNReal

variable {X : Type*} [Lattice X] [MeasurableSpace X]

namespace Operations

variable (op : Operations X) (μ : ProbabilityMeasure X)

def removed (n : ℕ) := outgoing (op.iterate μ n)

def inserted (n : ℕ) := incoming (op.iterate μ n)

def remaining (n : ℕ) : ℝ := ∑' k, op.crossingProbability μ (k + n)

theorem remaining_eq (n : ℕ) :
    (Transfer.tail (op.removed μ) n).real Set.univ = op.remaining μ n := by
  unfold Transfer.tail remaining
  have hf : ∀ k, op.removed μ (k + n) Set.univ ≠ ∞ :=
    fun k => measure_ne_top (outgoing (op.iterate μ (k + n))) Set.univ
  rw [measureReal_def, Measure.sum_apply _ MeasurableSet.univ, ENNReal.tsum_toReal_eq hf]
  apply tsum_congr
  intro k
  rw [removed, outgoing_mass]
  rfl

theorem crossing_nonneg (n : ℕ) : 0 ≤ op.crossingProbability μ n := ENNReal.toReal_nonneg

end Operations

namespace Dimension

variable [OrderTop X] (D : Dimension X) (op : Operations X) (μ : ProbabilityMeasure X)

theorem cumulative_bound (hd : Measurable D.dim) (n : ℕ) :
    ∑ k ∈ range n, op.crossingProbability μ k ≤ ∫ x, D.budget x ∂(μ : Measure X) := by
  have h : (∑ k ∈ range n, op.crossingProbability μ k) +
      (∫ x, D.budget x ∂(op.iterate μ n : Measure X)) ≤ ∫ x, D.budget x ∂(μ : Measure X) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, op.iterate_succ]
      have hp : op.crossingProbability μ n ≤ (∫ x, D.budget x ∂(op.iterate μ n : Measure X))
          - (∫ x, D.budget x ∂(op.uncross (op.iterate μ n) : Measure X)) :=
        D.measurable_crossing_bound op _ (D.measurable_crossings op hd) hd
      linarith
  exact (le_add_of_nonneg_right (integral_nonneg D.budget_nonneg)).trans h

theorem summable_crossing (hd : Measurable D.dim) : Summable (op.crossingProbability μ) :=
  summable_of_sum_range_le (op.crossing_nonneg μ) (D.cumulative_bound op μ hd)

theorem total_motion (hd : Measurable D.dim) :
    (∑' n, op.crossingProbability μ n) ≤ (∫ x, D.budget x ∂(μ : Measure X)) ∧
      (∫ x, D.budget x ∂(μ : Measure X)) ≤ (D.dim ⊤ : ℝ) ^ 2 / 4 := by
  refine ⟨Real.tsum_le_of_sum_range_le (op.crossing_nonneg μ) (D.cumulative_bound op μ hd), ?_⟩
  have hu := integral_mono (D.budget_test hd (μ : Measure X)) (integrable_const _) D.budget_le
  simpa using hu

theorem as_transfer (hd : Measurable D.dim) :
    Transfer (op.iterate μ) (op.removed μ) (op.inserted μ) := by
  constructor
  · intro n
    rw [op.iterate_succ]
    exact op.balance _
  · intro n
    rw [Operations.removed, Operations.inserted, Operations.outgoing_mass, op.incoming_mass]
  · have he (n : ℕ) : op.removed μ n Set.univ = ENNReal.ofReal (op.crossingProbability μ n) := by
      rw [Operations.removed, Operations.outgoing_mass, Operations.crossingProbability]
      dsimp only [measureReal_def]
      rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [he]
    exact (D.summable_crossing op μ hd).tsum_ofReal_ne_top

theorem remaining_tendsto (hd : Measurable D.dim) :
    Tendsto (op.remaining μ) atTop (𝓝 0) := by
  have h := (D.as_transfer op μ hd).tail_tendsto
  simp_rw [op.remaining_eq] at h
  exact h

end Dimension

end AnalyticSpectrum.Uncross
