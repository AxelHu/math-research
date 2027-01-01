import PNMajorant
import Mathlib.Order.Interval.Finset.Nat

/-! # From the exceptional rows to the complete quadratic mean -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

def flag (s : Finset ℕ) (i : ℕ) : ℝ := if i ∈ s then 1 else 0

theorem flag_sum (s : Finset ℕ) (N : ℕ) : ∑ i ∈ range N, flag s i ≤ s.card := by
  unfold flag
  rw [sum_boole]
  have inc : (range N).filter (· ∈ s) ⊆ s := by
    intro x hx
    exact (mem_filter.mp hx).2
  exact_mod_cast card_le_card inc

theorem rectangle (A : ℕ → ℕ → ℝ) (N J : ℕ) (s : Finset ℕ)
    {e : ℝ} (he : 0 < e) (h1 : ∀ i j, A i j ≤ 1)
    (hs : ∀ i j, A i j = A j i)
    (h : ∀ i < N, i ∉ s → ∀ j < i, j+J ≤ i → A i j ≤ e) :
    ∑ i ∈ range N, ∑ j ∈ range N, A i j ≤
      (N:ℝ)*(N*e + 2*s.card + (2*J+1)) := by
  have row (i : ℕ) (hi : i ∈ range N) :
      ∑ j ∈ range N, A i j ≤ (N:ℝ)*(e+flag s i) + s.card + (2*J+1) := by
    let S := Icc (i-J) (i+J)
    have inc : ∑ j ∈ range N, A i j ≤
        ∑ j ∈ range N, (e+flag s i+flag s j+flag S j) := by
      refine sum_le_sum (fun j hj => ?_)
      have fi : 0 ≤ flag s i := by simp only [flag]; split <;> norm_num
      have fj : 0 ≤ flag s j := by simp only [flag]; split <;> norm_num
      have fn : 0 ≤ flag S j := by simp only [flag]; split <;> norm_num
      have f := h1 i j
      by_cases a : i ∈ s
      · have : flag s i = 1 := if_pos a
        linarith
      by_cases b : j ∈ s
      · have : flag s j = 1 := if_pos b
        linarith
      by_cases c : j ∈ S
      · have : flag S j = 1 := if_pos c
        linarith
      have far : j < i-J ∨ i+J < j := by
        simp only [S,mem_Icc] at c
        omega
      rcases far with before | after
      · linarith [h i (mem_range.mp hi) a j (by omega) (by omega)]
      · linarith [hs i j, h j (mem_range.mp hj) b i (by omega) (by omega)]
    have card : (S.card:ℝ) ≤ 2*J+1 := by
      have hcard : S.card ≤ 2*J+1 := by
        simp only [S,Nat.card_Icc]
        omega
      exact_mod_cast hcard
    rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at inc
    linarith [flag_sum s N,flag_sum S N]
  refine (sum_le_sum row).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_range, ← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left (flag_sum s N) (Nat.cast_nonneg (α := ℝ) N)]

end Normality
