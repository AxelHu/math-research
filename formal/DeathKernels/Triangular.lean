import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Row-finite matrix multiplication on the entire half-line. -/

noncomputable section
namespace DeathKernels

open Finset

abbrev Kernel := ℕ → ℕ → ℝ

def Lower (P : Kernel) : Prop := ∀ ⦃n j : ℕ⦄, n < j → P n j = 0

def mul (P K : Kernel) (n j : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), P n k * K k j

def Commutes (P K : Kernel) : Prop := mul P K = mul K P

def diag (P : Kernel) (n : ℕ) := P n n

variable {P K L : Kernel}

theorem Commutes.symm (h : Commutes P K) : Commutes K P := Eq.symm h

theorem Commutes.at_entry (h : Commutes P K) (n j : ℕ) : mul P K n j = mul K P n j :=
  congrFun (congrFun h n) j

theorem Lower.mul (h : Lower K) (P : Kernel) : Lower (mul P K) := by
  intro n j hj
  refine sum_eq_zero fun k hk => ?_
  rw [h (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) hj), mul_zero]

theorem diag_mul (h : Lower K) (P : Kernel) (n : ℕ) :
    diag (mul P K) n = diag P n * diag K n := by
  unfold diag mul
  apply sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))
  intro k hk hne
  have hkn := mem_range.mp hk
  rw [h (show k < n by omega), mul_zero]

theorem mul_assoc_lower (h : Lower K) (P L : Kernel) :
    mul (mul P K) L = mul P (mul K L) := by
  funext n j
  simp only [mul, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [mul_sum]
  have hkn := mem_range.mp hk
  symm
  refine sum_subset (range_mono (by omega : k+1 ≤ n+1)) ?_
  intro i _ hi
  rw [h (show k < i by simp only [mem_range] at hi; omega), zero_mul, mul_zero]

theorem Commutes.mul_right (h : Commutes P K) (g : Commutes P L)
    (hP : Lower P) (hK : Lower K) (hL : Lower L) : Commutes P (mul K L) := by
  unfold Commutes at *
  rw [← mul_assoc_lower hK, h, mul_assoc_lower hP, g, mul_assoc_lower hL]

theorem mul_sub_right (P K L : Kernel) :
    mul P (K - L) = mul P K - mul P L := by
  funext n j
  simp only [mul, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem mul_sub_left (P K L : Kernel) :
    mul (K - L) P = mul K P - mul L P := by
  funext n j
  simp only [mul, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem Commutes.sub_right (h : Commutes P K) (g : Commutes P L) :
    Commutes P (K-L) := by
  unfold Commutes at *
  rw [mul_sub_left, mul_sub_right, h, g]

end DeathKernels
