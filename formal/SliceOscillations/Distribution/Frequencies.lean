import SliceOscillations.Distribution.AverageBound
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Empirical probabilities keep their multiplicities. The index n
stands for the first n+1 observations, so even the first empirical
measure is a probability. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Frequencies

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal

def raw (a : ℕ → ℝ) (n : ℕ) : Measure ℝ :=
  ((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k ∈ Finset.range (n+1), Measure.dirac (a k)

theorem formula (a : ℕ → ℝ) (n : ℕ) (U : Set ℝ) [DecidablePred (· ∈ U)] :
    raw a n U = (↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ *
      ↑((Finset.range (n+1)).filter fun k => a k ∈ U).card := by
  rw [raw,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply]
  congr 1
  simp only [Measure.dirac_apply,Set.indicator,Pi.one_apply,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one]

instance probability (a : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (raw a n) := by
  classical
  constructor
  rw [formula,Finset.filter_true_of_mem (fun k _ => mem_univ (a k)),Finset.card_range]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

def series (a : ℕ → ℝ) (n : ℕ) : ProbabilityMeasure ℝ := ⟨raw a n,inferInstance⟩

theorem integral (a : ℕ → ℝ) (n : ℕ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂raw a n = avg (fun k => φ (a k)) (n+1) := by
  rw [raw,integral_smul_measure,integral_finset_sum_measure (fun _ _ =>
    integrable_dirac (by finiteness))]
  simp only [avg,integral_dirac,smul_eq_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]

variable {a : ℕ → ℝ} {μ : ProbabilityMeasure ℝ}

theorem weak (law : ∀ φ : ℝ → ℝ, Continuous φ →
    Tendsto (avg (fun n => φ (a n))) atTop (𝓝 (∫ x, φ x ∂(μ : Measure ℝ)))) :
    Tendsto (series a) atTop (𝓝 μ) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ => ?_
  have h := (law φ φ.continuous).comp (tendsto_add_atTop_nat 1)
  exact h.congr' (Eventually.of_forall fun n => (integral a n φ).symm)

theorem sets (h : Tendsto (series a) atTop (𝓝 μ)) {U : Set ℝ}
    [DecidablePred (· ∈ U)] (c : (μ : Measure ℝ) (frontier U) = 0) :
    Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter fun k => a k ∈ U).card : ℝ)
      / (↑(n+1 : ℕ) : ℝ)) atTop (𝓝 ((μ : Measure ℝ).real U)) := by
  have w := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h c
  refine ((ENNReal.tendsto_toReal (measure_ne_top (μ : Measure ℝ) U)).comp w).congr'
    (Eventually.of_forall fun n => ?_)
  change (raw a n U).toReal = _
  rw [formula,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast,inv_mul_eq_div]

end SliceOscillations.Distribution.Frequencies
