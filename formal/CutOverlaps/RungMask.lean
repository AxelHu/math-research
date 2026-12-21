import CutOverlaps.RungBudget

/-! A single column inequality for an arbitrary
nonnegative reference motion profile. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

def cheap (E T : Finset ℕ) (f : ℕ → ℝ) := ∑ k ∈ T, if k ∈ E then 0 else f k

def total (E T : Finset ℕ) (B l : ℕ) (f : ℕ → ℝ) :=
  (2:ℝ)^(B+1)*cheap E T f + (2:ℝ)⁻¹ ^ l * ∑ k ∈ T, f k

theorem column {E S : Finset ℕ} (B l : ℕ) (far : ∀ s ∈ S, s ∉ expand B l E)
    (k : ℕ) (a : ℝ) (nn : 0 ≤ a) :
    ∑ s ∈ S, cap B s k*a ≤
      (2:ℝ)^(B+1)*(if k ∈ E then 0 else a) + (2:ℝ)⁻¹ ^ l * a := by
  rw [←sum_mul]
  by_cases hk : k ∈ E
  · rw [if_pos hk,mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_right (remote B l far hk) nn
  rw [if_neg hk]
  exact (mul_le_mul_of_nonneg_right (cap_sum S B k) nn).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) nn))

theorem charge {E S : Finset ℕ} (T : Finset ℕ) (B l : ℕ)
    (far : ∀ s ∈ S, s ∉ expand B l E) (f : ℕ → ℝ) (nn : ∀ k, 0 ≤ f k) :
    ∑ s ∈ S, ∑ k ∈ T, cap B s k * f k ≤ total E T B l f := by
  rw [sum_comm,total,cheap,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun k _ => column B l far k (f k) (nn k)

end CutOverlaps.Dictionary.Transfer
