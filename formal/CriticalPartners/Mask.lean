import CriticalPartners.Rounding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-! Zero blocks at the prescribed powers of two.
All estimates apply to an arbitrary subwindow, including a whole prefix. -/

noncomputable section

namespace CriticalPartners

open Finset
open scoped Classical

def forced (i : ℕ) : Prop := ∃ m : ℕ, 2 ^ m ≤ i ∧ i < 2 ^ m + m

def free (w : ℕ → ℝ) (i : ℕ) : ℕ := if forced i then 0 else increment w i

variable {w h : ℕ → ℝ} {D j n L : ℕ}

theorem zero_block (w : ℕ → ℝ) {i m : ℕ} (hi : 2 ^ m ≤ i) (hi' : i < 2 ^ m + m) :
    free w i = 0 := if_pos ⟨m, hi, hi'⟩

theorem free_le (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ D) (i : ℕ) :
    free w i ≤ D := by
  unfold free
  split
  · exact Nat.zero_le _
  · exact increment_le h₀ h₁ i

theorem deletion_count (j : ℕ) (hL : n ≤ 2 ^ L) :
    #{i ∈ Ico j n | forced i} ≤ L ^ 2 := by
  let blocks (m : ℕ) := Ico (2 ^ m) (2 ^ m + m)
  have hsub : {i ∈ Ico j n | forced i} ⊆ (range L).biUnion blocks := by
    intro i hi
    obtain ⟨hin, m, hmi, him⟩ := mem_filter.mp hi
    have hm : m < L := by
      by_contra! hm
      have hpow := Nat.pow_le_pow_right (n := 2) (by decide) hm
      exact (not_le.mpr (mem_Ico.mp hin).2) ((hL.trans hpow).trans hmi)
    exact mem_biUnion.mpr ⟨m, mem_range.mpr hm, mem_Ico.mpr ⟨hmi, him⟩⟩
  calc
    _ ≤ #((range L).biUnion blocks) := card_le_card hsub
    _ ≤ ∑ m ∈ range L, #(blocks m) := card_biUnion_le
    _ ≤ ∑ _m ∈ range L, L := by
      apply sum_le_sum
      intro m hm
      simpa only [blocks, Nat.card_Ico, Nat.add_sub_cancel_left] using (mem_range.mp hm).le
    _ = _ := by simp [sq]

def window (w h : ℕ → ℝ) (j n : ℕ) : ℝ := ∑ i ∈ Ico j n, (free w i : ℝ) * h i

theorem deletion_loss (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ D)
    (hh : ∀ i, |h i| ≤ 1) (j : ℕ) (hL : n ≤ 2 ^ L) :
    |(∑ i ∈ Ico j n, (increment w i : ℝ) * h i) - window w h j n| ≤ D * (L : ℝ) ^ 2 := by
  have he : (∑ i ∈ Ico j n, (increment w i : ℝ) * h i) - window w h j n =
      ∑ i ∈ Ico j n with forced i, (increment w i : ℝ) * h i := by
    unfold window
    rw [← sum_sub_distrib, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hf : forced i <;> simp [free, hf]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Ico j n with forced _i, (D : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, Nat.abs_cast]
      apply (mul_le_of_le_one_right (by positivity) (hh i)).trans
      exact_mod_cast increment_le h₀ h₁ i
    _ = (#{i ∈ Ico j n | forced i} : ℝ) * D := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast deletion_count j hL

/-- Actual free-bit count times a fluctuating weight, including cumulative
rounding and every prescribed deletion, with an explicit uniform error. -/
theorem window_error (h₀ : ∀ i, 0 ≤ w i) (h₁ : ∀ i, w i ≤ D)
    (hh : ∀ i, |h i| ≤ 1) (hjn : j ≤ n) (hL : n ≤ 2 ^ L) :
    |window w h j n - ∑ i ∈ Ico j n, w i * h i| ≤
      D * (L : ℝ) ^ 2 + (2 + variation h j n) := by
  apply (abs_sub_le _ (∑ i ∈ Ico j n, (increment w i : ℝ) * h i) _).trans
  rw [abs_sub_comm (window w h j n)]
  exact add_le_add (deletion_loss h₀ h₁ hh j hL) (rounded_window h₀ hh hjn)

end CriticalPartners
