import TwoLines.AddressCells
import TwoLines.MobiusGauge

/-!
# Uniform distortion and separation of address cells

At depth n the image of a cell has chart diameter at most 272 times
the derivative product at any one of its points. Leaving that cell
costs at least four epsilon times the same product.
-/

namespace TwoLines

noncomputable section

open Set

variable (N : ℕ) [NeZero N]

def chartGap (x y : ℝ) : ℝ := ‖chartPoint N x - chartPoint N y‖

theorem chartGap_nonneg (x y : ℝ) : 0 ≤ chartGap N x y := norm_nonneg _

theorem chartGap_le (x y : ℝ) : chartGap N x y ≤ 16 :=
  (norm_sub_le _ _).trans (by linarith [chartPoint_bound N x, chartPoint_bound N y])

theorem chartGap_separation {x y : ℝ} (hxy : digit N x ≠ digit N y) :
    68 * eps N ≤ chartGap N x y := by
  rw [chartGap, chartPoint, chartPoint, code_eq N x, code_eq N y]
  exact H_f_separation hxy (code_mem N _) (code_mem N _)

theorem upperGauge_cell (n : ℕ) {x y : ℝ} (hy : y ∈ addressCell N n x) :
    upperGauge (chartGap N x y) ≤ 272 * Real.exp (-costSum N n x) := by
  induction n generalizing x y with
  | zero =>
    rw [costSum_zero, neg_zero, Real.exp_zero, mul_one, upperGauge]
    have h := chartGap_le N x y
    nlinarith [chartGap_nonneg N x y]
  | succ n ih =>
    obtain ⟨he, ht⟩ := (mem_addressCell_succ N n (addressCell_subset N _ _ hy)).mp hy
    have hs : upperGauge (chartGap N x y) ≤
        branchScale N x * upperGauge (chartGap N (shift N x) (shift N y)) := by
      rw [chartGap, chartPoint_eq N x, chartPoint_eq N y, ← he]
      exact upperGauge_step _ (chartPoint_bound N _) (chartPoint_bound N _)
    rw [costScale_succ, mul_left_comm]
    exact hs.trans (mul_le_mul_of_nonneg_left (ih ht) (branchScale_pos N x).le)

theorem lowerGauge_outside (n : ℕ) {x y : ℝ} (hy : y ∈ Ico (0:ℝ) 1)
    (hn : y ∉ addressCell N n x) :
    4 * eps N * Real.exp (-costSum N n x) ≤ lowerGauge (chartGap N x y) := by
  induction n generalizing x y with
  | zero => exact (hn hy).elim
  | succ n ih =>
    by_cases he : digit N x = digit N y
    · have ht : shift N y ∉ addressCell N n (shift N x) :=
        fun h => hn ((mem_addressCell_succ N n hy).mpr ⟨he, h⟩)
      have hs : branchScale N x * lowerGauge (chartGap N (shift N x) (shift N y)) ≤
          lowerGauge (chartGap N x y) := by
        unfold chartGap
        rw [chartPoint_eq N x, chartPoint_eq N y, ← he]
        exact lowerGauge_step _ (chartPoint_bound N _) (chartPoint_bound N _)
      rw [costScale_succ, mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (ih (shift_mem N hy) ht)
        (branchScale_pos N x).le).trans hs
    · have hl : Real.exp (-costSum N (n+1) x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (costSum_nonneg N _ _))
      have hp := eps_pos N
      apply (mul_le_of_le_one_right (by positivity) hl).trans
      rw [lowerGauge, le_div_iff₀ (by linarith [chartGap_nonneg N x y])]
      nlinarith [chartGap_separation N he, mul_le_mul_of_nonneg_left
        (chartGap_le N x y) hp.le]

theorem chartGap_cell (n : ℕ) {x y : ℝ} (hy : y ∈ addressCell N n x) :
    chartGap N x y ≤ 272 * Real.exp (-costSum N n x) := by
  refine le_trans ?_ (upperGauge_cell N n hy)
  unfold upperGauge
  nlinarith [sq_nonneg (chartGap N x y)]

theorem chartGap_outside (n : ℕ) {x y : ℝ} (hy : y ∈ Ico (0:ℝ) 1)
    (hn : y ∉ addressCell N n x) :
    4 * eps N * Real.exp (-costSum N n x) ≤ chartGap N x y := by
  exact (lowerGauge_outside N n hy hn).trans
    (div_le_self (chartGap_nonneg N x y) (le_add_of_nonneg_right (chartGap_nonneg N x y)))

end
end TwoLines
