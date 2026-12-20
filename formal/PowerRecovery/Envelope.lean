import PowerRecovery.Weights

/-! The square-grid weights are summable uniformly in the degree.
The extra node 1/2 has product bounded below by 1/2. -/

noncomputable section
namespace PowerRecovery.Grid

open Finset

def t (j : ℕ) : ℝ := if j = 0 then 1/2 else j

def envelope (j : ℕ) : ℝ := if j = 0 then 4 else 4 / (j : ℝ)^2

theorem envelope_nonneg (j : ℕ) : 0 ≤ envelope j := by
  unfold envelope
  split <;> positivity

@[simp] theorem t_zero : t 0 = 1/2 := by simp [t]
@[simp] theorem t_succ (i : ℕ) : t (i+1) = i+1 := by simp [t]

theorem t_pos (i : ℕ) : 0 < t i := by
  cases i with
  | zero => norm_num
  | succ i =>
    rw [t_succ]
    positivity

theorem square_sum (n : ℕ) :
    ∑ i ∈ range (n+1), 1 / ((i : ℝ)+1)^2 ≤ 2 - 1 / ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    refine (add_le_add_left ih _).trans ?_
    field_simp
    linarith

theorem square_sum_le (n : ℕ) : ∑ i ∈ range n, 1 / ((i : ℝ)+1)^2 ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n => exact (square_sum n).trans (sub_le_self _ (by positivity))

theorem envelope_sum (n : ℕ) : ∑ j : Fin (n+1), envelope j ≤ 12 := by
  rw [Fin.sum_univ_eq_sum_range envelope, sum_range_succ']
  have hx : ∀ i, envelope (i+1) = 4 * (1 / ((i : ℝ)+1)^2) := by
    intro i
    simp [envelope, div_eq_mul_inv]
  simp only [hx, ← mul_sum, show envelope 0 = 4 by simp [envelope]]
  linarith only [square_sum_le n]

theorem half_product (n : ℕ) :
    1/2 ≤ ∏ i ∈ range n, (1 - 1 / ((i : ℝ)+1)^2 / 4) := by
  have h (k : ℕ) : 1 - (∑ i ∈ range k, 1 / ((i : ℝ)+1)^2) / 4 ≤
      ∏ i ∈ range k, (1 - 1 / ((i : ℝ)+1)^2 / 4) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [prod_range_succ, sum_range_succ]
      have ht : 1 / ((k : ℝ)+1)^2 ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      have hs : 0 ≤ ∑ i ∈ range k, 1 / ((i : ℝ)+1)^2 := by positivity
      have hu : 0 ≤ 1 / ((k : ℝ)+1)^2 := by positivity
      linarith only [mul_nonneg hs hu]
  exact le_trans (by linarith only [square_sum_le n]) (h n)

end PowerRecovery.Grid
