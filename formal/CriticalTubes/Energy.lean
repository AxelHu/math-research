import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

noncomputable section

open MeasureTheory Real Filter Topology

namespace CriticalTubes

variable {ι Ω : Type*}

/-- A scale selection inequality with the full pairwise overlap energy.
There is no order or spacing condition on the finite index set. -/
theorem pointwise_energy (s : Finset ι) (y : ι → ℝ) {M : ℝ}
    (h₀ : 0 ≤ M) (hy : ∀ i ∈ s, 0 ≤ y i) (hm : ∀ i ∈ s, y i ≤ M) (t : ℝ) :
    2 * t * (∑ i ∈ s, y i) ≤ M + t ^ 2 * ∑ i ∈ s, ∑ j ∈ s, min (y i) (y j) := by
  rcases h₀.eq_or_lt with h | h
  · have hz : ∀ i ∈ s, y i = 0 := fun i hi => ((hm i hi).trans_eq h.symm).antisymm (hy i hi)
    rw [Finset.sum_eq_zero hz, mul_zero, ← h, zero_add]
    exact mul_nonneg (sq_nonneg _) <| Finset.sum_nonneg fun i hi =>
      Finset.sum_nonneg fun j hj => le_min (hy i hi) (hy j hj)
  have hb : (∑ i ∈ s, y i) ^ 2 ≤ M * ∑ i ∈ s, ∑ j ∈ s, min (y i) (y j) := by
    rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total (y i) (y j) with he | he
    · rw [min_eq_left he, mul_comm (y i)]
      exact mul_le_mul_of_nonneg_right (hm j hj) (hy i hi)
    · rw [min_eq_right he]
      exact mul_le_mul_of_nonneg_right (hm i hi) (hy j hj)
  apply le_of_mul_le_mul_left _ h
  nlinarith only [sq_nonneg (M - t * ∑ i ∈ s, y i),
    mul_le_mul_of_nonneg_left hb (sq_nonneg t)]

/-- A bounded total energy implies a large maximum with the sharp
quadratic constant. All moments are with respect to the same measure. -/
theorem energy_bound {γ c C W B S : ℝ} (hc : 0 ≤ c) (hC : 0 < C)
    (hs : c * γ ≤ S) (hb : B ≤ C * γ) (he : ∀ t : ℝ, 2 * t * S ≤ W + t ^ 2 * B) :
    c ^ 2 / C * γ ≤ W := by
  have ha := le_trans (mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 2 * (c / C) by positivity)) (he (c / C))
  have hd := ha.trans (add_le_add_right (mul_le_mul_of_nonneg_left hb
    (sq_nonneg (c / C))) W)
  field_simp at hd ⊢
  linarith only [hd]

end CriticalTubes
