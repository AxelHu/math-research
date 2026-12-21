import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cumulative rounding of real digit rates in every half-open window.
Index i refers to binary level i + 1 in the paper. -/

noncomputable section

namespace CriticalPartners

open Finset

def targetCount (w : ℕ → ℝ) (n : ℕ) : ℕ := ⌊∑ i ∈ range n, w i⌋₊

def increment (w : ℕ → ℝ) (i : ℕ) : ℕ := targetCount w (i + 1) - targetCount w i

def remainder (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  targetCount w n - ∑ i ∈ range n, w i

def variation (h : ℕ → ℝ) (j n : ℕ) : ℝ := ∑ i ∈ Ico j n, |h i - h (i + 1)|

variable {w h : ℕ → ℝ} {D j n : ℕ}

theorem increment_le (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ D) (i : ℕ) :
    increment w i ≤ D := by
  have h : 0 ≤ ∑ l ∈ range i, w l := sum_nonneg (fun l _ => h₀ l)
  unfold increment targetCount
  rw [sum_range_succ]
  apply Nat.sub_le_iff_le_add.mpr
  rw [add_comm D, ← Nat.floor_add_natCast h]
  exact Nat.floor_mono (add_le_add_right (h₁ i) _)

theorem remainder_abs (h₀ : ∀ i, 0 ≤ w i) (i : ℕ) : |remainder w i| ≤ 1 := by
  have h : 0 ≤ ∑ l ∈ range i, w l := sum_nonneg (fun l _ => h₀ l)
  unfold remainder targetCount
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (∑ l ∈ range i, w l)],
    by linarith [Nat.floor_le h]⟩

theorem increment_error (h₀ : ∀ i, 0 ≤ w i) (i : ℕ) :
    (increment w i : ℝ) - w i = remainder w (i + 1) - remainder w i := by
  have h : targetCount w i ≤ targetCount w (i + 1) := by
    unfold targetCount
    rw [sum_range_succ]
    exact Nat.floor_mono (le_add_of_nonneg_right (h₀ i))
  unfold increment remainder
  rw [Nat.cast_sub h, sum_range_succ]
  ring

theorem abel (e h : ℕ → ℝ) (hjn : j ≤ n) :
    (∑ i ∈ Ico j n, (e (i + 1) - e i) * h i) =
      e n * h n - e j * h j + ∑ i ∈ Ico j n, e (i + 1) * (h i - h (i + 1)) := by
  rw [← sum_Ico_sub (fun i => e i * h i) hjn, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem rounded_window (h₀ : ∀ i, 0 ≤ w i) (hh : ∀ i, |h i| ≤ 1) (hjn : j ≤ n) :
    |(∑ i ∈ Ico j n, (increment w i : ℝ) * h i) -
      ∑ i ∈ Ico j n, w i * h i| ≤ 2 + variation h j n := by
  have ha (i : ℕ) (x : ℝ) : |remainder w i * x| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (remainder_abs h₀ i)
  rw [← sum_sub_distrib]
  simp only [← sub_mul, increment_error h₀]
  rw [abel _ _ hjn]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have h₁ := (ha n (h n)).trans (hh n)
    have h₂ := (ha j (h j)).trans (hh j)
    exact (abs_sub _ _).trans (by linarith)
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ha (i + 1) _))

end CriticalPartners
