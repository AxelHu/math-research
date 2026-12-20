import PowerRecovery.Ideal

/-! All ordinary nodes, including the half-index, and one distant
node can be represented by the odd component parameters. -/

noncomputable section
namespace PowerRecovery.Grid

open Real

def L (n : ℕ) (D : ℝ) := 128 * (n : ℝ)^2 * D
def center (n : ℕ) (D : ℝ) (j : ℕ) := L n D / t j ^ 2
def loss (n j : ℕ) := t j ^ 2 / (2 * (n : ℝ)^2)
def rounded (b : ℝ) := ⌊(b-2)/2⌋₊

theorem rounded_bounds {b : ℝ} (hb : 2 ≤ b) :
    |param (rounded b) - b| ≤ 1 := by
  have hp := Nat.floor_le (by linarith : 0 ≤ (b-2)/2)
  have ht := Nat.lt_floor_add_one ((b-2)/2)
  unfold param degree rounded
  push_cast
  rw [abs_le]
  constructor <;> linarith

theorem t_gap {j i : ℕ} (hne : i ≠ j) : 1/2 ≤ |t i - t j| := by
  suffices ∀ k l : ℕ, k < l → 1/2 ≤ t l - t k by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (this i j h).trans (le_abs_self _)
    · exact (this j i h).trans (le_abs_self _)
  intro k l h
  have h1 : (k : ℝ)+1 ≤ (l : ℝ) := by exact_mod_cast h
  rw [show t l = l from if_neg (by omega)]
  cases k with
  | zero =>
    rw [t_zero]
    rw [Nat.cast_zero] at h1
    linarith
  | succ k =>
    rw [t_succ]
    rw [Nat.cast_succ] at h1
    linarith

theorem t_le {n i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) : t i ≤ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  unfold t
  split
  · linarith
  · exact_mod_cast hi

theorem t_lower (j : ℕ) : 1/2 ≤ t j := by
  cases j with
  | zero => rw [t_zero]
  | succ j =>
    rw [t_succ]
    linarith [Nat.cast_nonneg (α := ℝ) j]

theorem gap {n i j : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (hij : i ≠ j) :
    1 ≤ 2 * (n : ℝ) * ideal j i := by
  have hp := t_pos i
  rw [ideal, ← mul_div_assoc, le_div_iff₀ (by positivity), sq_sub_sq, abs_mul,
    abs_of_pos (add_pos hp (t_pos j))]
  have h : t i ≤ 2 * (n : ℝ) * |t i - t j| := by
    refine (t_le hn hi).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (t_gap hij) (Nat.cast_nonneg (α := ℝ) n)]
  rw [one_mul, pow_two, mul_comm (t i + t j), ← mul_assoc]
  exact mul_le_mul h (le_add_of_nonneg_right (t_pos j).le) hp.le (hp.le.trans h)

end PowerRecovery.Grid
