import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Prefix selections
A positive submeasure of small deficit can be enlarged to entire good
prefixes. All tests survive with bounded enlargement. A second test may
then be imposed conditionally in each retained prefix.
-/

open Finset
open scoped Classical
noncomputable section
namespace PinnedBands

variable {I J : Type*} [Fintype I]

/-- The retained whole-prefix labels. -/
def retain (p g : I → ℝ) : Finset I := univ.filter (fun i => p i ≤ 2 * g i)

theorem dropped_weight (p g : I → ℝ) (h : ∀ i, g i ≤ p i) :
    ∑ i ∈ univ \ retain p g, p i ≤ 2 * ∑ i, (p i - g i) := by
  classical
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ univ \ retain p g, 2 * (p i - g i) := by
      apply sum_le_sum
      intro i hi
      have hn := (mem_sdiff.mp hi).2
      simp [retain] at hn
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      mul_nonneg (by norm_num) (sub_nonneg.mpr (h i))

/-- When a retained prefix meets a small ball, all its previously retained
good mass is inside the enlarged ball. -/
theorem coarse_cap (p g : I → ℝ) (hit : Finset I) (U : ℝ)
    (hg : ∀ i, 0 ≤ g i) (h : ∑ i ∈ hit, g i ≤ U) :
    ∑ i ∈ hit ∩ retain p g, p i ≤ 2 * U := by
  classical
  calc
    _ ≤ ∑ i ∈ hit ∩ retain p g, 2 * g i := by
      apply sum_le_sum
      intro i hi
      exact (mem_filter.mp (mem_inter.mp hi).2).2
    _ ≤ 2 * U := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg inter_subset_left (fun i _ _ => hg i)).trans h)
        (by norm_num)

/-- No independence of the two readings is required. The fine cap is
applied after the first stop, separately in each fresh suffix. -/
theorem joint_cap (p g : I → ℝ) (hit : Finset I) (q : I → J → ℝ)
    (fine : I → Finset J) {U V : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i) (hv : 0 ≤ V)
    (h : ∑ i ∈ hit, g i ≤ U)
    (hf : ∀ i ∈ hit ∩ retain p g, ∑ j ∈ fine i, q i j ≤ V) :
    ∑ i ∈ hit ∩ retain p g, ∑ j ∈ fine i, p i * q i j ≤ 2 * U * V := by
  classical
  calc
    _ ≤ ∑ i ∈ hit ∩ retain p g, p i * V := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hf i hi) (hp i)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (coarse_cap p g hit U hg h) hv

omit [Fintype I] in
/-- Divide a joint cap only by the weight of the *stopped* calendar,
not by an infinite-sequence probability. -/
theorem divide_calendar (p : I → ℝ) (hit : Finset I) {m cap bound : ℝ}
    (hm : 0 < m) (h : ∑ i ∈ hit, p i ≤ cap) (hc : cap ≤ bound * m) :
    ∑ i ∈ hit, p i / m ≤ bound := by
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ hm).mpr (h.trans hc)

end PinnedBands
