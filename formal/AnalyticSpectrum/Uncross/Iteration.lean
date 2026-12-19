import AnalyticSpectrum.Uncross.Stability
import Mathlib.Tactic.FieldSimp

/-! Explicit bounds along the deterministic sequence of pair replacements.
All submodular tests decrease simultaneously and the sum of all crossing
probabilities over every finite initial interval is at most d^2 / 4. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [Lattice X]

namespace Dimension

variable [OrderTop X] (D : Dimension X)

/-- The remaining budget in the squared-rank argument. -/
def budget (x : X) : ℝ := (D.dim x : ℝ) * ((D.dim ⊤ : ℝ) - D.dim x)

theorem budget_nonneg : 0 ≤ D.budget := by
  intro x
  exact mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (Nat.cast_le.mpr (D.strict.monotone le_top)))

theorem budget_le (x : X) : D.budget x ≤ (D.dim ⊤ : ℝ) ^ 2 / 4 := by
  unfold budget
  nlinarith [sq_nonneg ((D.dim x : ℝ) - (D.dim ⊤ : ℝ) / 2)]

theorem change_budget (z : X × X) : change D.budget z = -change D.score z := by
  have h : (D.dim (z.1 ⊓ z.2) : ℝ) + D.dim (z.1 ⊔ z.2) = D.dim z.1 + (D.dim z.2 : ℝ) := by
    exact_mod_cast D.modular z.1 z.2
  unfold change budget score
  have he := congrArg (fun t : ℝ => (D.dim ⊤ : ℝ) * t) h
  dsimp only at he
  linarith only [he]

variable [MeasurableSpace X]

theorem budget_test (hd : Measurable D.dim) : Test D.budget := by
  have hm : Measurable (fun x => (D.dim x : ℝ)) :=
    (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).measurable.comp hd
  have ht : Measurable D.budget := hm.mul (measurable_const.sub hm)
  intro μ _
  refine (integrable_const ((D.dim ⊤ : ℝ) ^ 2 / 4)).mono' ht.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.budget_nonneg x)]
  exact D.budget_le x

theorem score_test (hd : Measurable D.dim) : Test D.score := by
  have hm : Measurable (fun x => (D.dim x : ℝ)) :=
    (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).measurable.comp hd
  have ht : Measurable D.score := hm.pow_const 2
  intro μ _
  refine (integrable_const ((D.dim ⊤ : ℝ) ^ 2)).mono' ht.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  unfold score
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (D.strict.monotone le_top)) _

variable (op : Operations X) (μ : ProbabilityMeasure X)

theorem budget_drop (hb : Test D.budget) (ht : Test D.score) :
    (∫ x, D.budget x ∂(μ : Measure X)) - (∫ x, D.budget x ∂(op.uncross μ : Measure X)) =
      (∫ x, D.score x ∂(op.uncross μ : Measure X)) - ∫ x, D.score x ∂(μ : Measure X) := by
  have h := (op.change_formula μ hb).2
  simp_rw [D.change_budget, integral_neg] at h
  linarith [(op.change_formula μ ht).2]

end Dimension

variable [MeasurableSpace X]

namespace Operations

variable (op : Operations X) (μ : ProbabilityMeasure X)

def iterate (n : ℕ) : ProbabilityMeasure X := (op.uncross^[n]) μ

@[simp] theorem iterate_zero : op.iterate μ 0 = μ := rfl

theorem iterate_succ (n : ℕ) : op.iterate μ (n + 1) = op.uncross (op.iterate μ n) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_le {f : X → ℝ} (hf : Test f) (hs : Submodular f) (n : ℕ) :
    (∫ x, f x ∂(op.iterate μ n : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ]
    exact (op.integral_le _ hf hs).trans ih

def crossingProbability (n : ℕ) : ℝ :=
  let ν := (op.iterate μ n : Measure X)
  (ν.prod ν).real (crossings X)

end Operations

namespace Dimension

variable [OrderTop X] [TopologicalSpace X] [OrderClosedTopology X]
    [OpensMeasurableSpace (X × X)] (D : Dimension X) (op : Operations X)
    (μ : ProbabilityMeasure X)

theorem crossing_sum_add (hb : Test D.budget) (ht : Test D.score) (n : ℕ) :
    (∑ k ∈ range n, op.crossingProbability μ k) +
      (∫ x, D.budget x ∂(op.iterate μ n : Measure X)) ≤ ∫ x, D.budget x ∂(μ : Measure X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, op.iterate_succ]
    have h : op.crossingProbability μ n ≤ (∫ x, D.budget x ∂(op.iterate μ n : Measure X))
        - (∫ x, D.budget x ∂(op.uncross (op.iterate μ n) : Measure X)) := by
      rw [D.budget_drop op _ hb ht]
      exact D.crossing_bound op _ ht
    linarith

theorem crossing_sum (hb : Test D.budget) (ht : Test D.score) (n : ℕ) :
    ∑ k ∈ range n, op.crossingProbability μ k ≤ (D.dim ⊤ : ℝ) ^ 2 / 4 := by
  have hl := integral_nonneg (μ := (op.iterate μ n : Measure X)) D.budget_nonneg
  have hu := integral_mono (hb (μ : Measure X)) (integrable_const _) D.budget_le
  rw [integral_const] at hu
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hu
  linarith [D.crossing_sum_add op μ hb ht n]

theorem exists_small_crossing (hb : Test D.budget) (ht : Test D.score) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, op.crossingProbability μ k ≤ (D.dim ⊤ : ℝ) ^ 2 / (4 * n) := by
  by_contra! h
  let b := (D.dim ⊤ : ℝ) ^ 2 / (4 * n)
  have hsum : ∑ _k ∈ range n, b < ∑ k ∈ range n, op.crossingProbability μ k :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hn⟩ fun k hk => h k (mem_range.mp hk)
  have hlt := hsum.trans_le (D.crossing_sum op μ hb ht n)
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have he : (n : ℝ) * b = (D.dim ⊤ : ℝ) ^ 2 / 4 := by
    unfold b
    field_simp
  exact he.not_lt hlt

/-- A common improving law at one of the first n steps, with an explicit
crossing-probability bound. This finite-time result needs no compactness. -/
theorem finite_time (hd : Measurable D.dim) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, op.crossingProbability μ k ≤ (D.dim ⊤ : ℝ) ^ 2 / (4 * n) ∧
      ∀ f : X → ℝ, Test f → Submodular f →
        (∫ x, f x ∂(op.iterate μ k : Measure X)) ≤ ∫ x, f x ∂(μ : Measure X) := by
  obtain ⟨k, hk, h⟩ := D.exists_small_crossing op μ (D.budget_test hd) (D.score_test hd) hn
  exact ⟨k, hk, h, fun _ hf hs => op.iterate_le μ hf hs k⟩

end Dimension

end AnalyticSpectrum.Uncross
