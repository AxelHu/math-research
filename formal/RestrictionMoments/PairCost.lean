import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Optimizing the even moment estimate with its exact leading constant
-/

namespace RestrictionMoments

noncomputable section
open Stirling Real Filter
open scoped Topology

def pairCost (n : ℕ) :=
  ((2*n).factorial : ℝ) / ((4 : ℝ)^n * n.factorial)

theorem pair_le_factorial (n : ℕ) : pairCost n ≤ (n.factorial : ℝ) := by
  have h₁ : (2*n).factorial = n.centralBinom * n.factorial * n.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact (Nat.add_choose_mul_factorial_mul_factorial n n).symm
  have h₂ : (2*n).factorial ≤ n.factorial * (4^n * n.factorial) := by
    rw [h₁]
    apply (Nat.mul_le_mul_right n.factorial
      (Nat.mul_le_mul_right n.factorial (Nat.centralBinom_le_four_pow n))).trans
    exact le_of_eq (by ring)
  unfold pairCost
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast h₂

theorem factorial_upper {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤ exp 1 * n * ((n : ℝ) / exp 1)^n := by
  have h : stirlingSeq n ≤ stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact stirlingSeq'_antitone (Nat.zero_le k)
  rw [stirlingSeq_one, stirlingSeq, div_le_iff₀ (by positivity)] at h
  apply h.trans
  have hc : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : √(n : ℝ) ≤ n := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), ← mul_assoc,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)

def threshold (n : ℕ) (T : ℝ) :=
  ((n : ℝ) / exp 1) * exp ((T + log (2 * exp 1 * n)) / n)

theorem optimize {n : ℕ} (hn : 0 < n) {T M : ℝ}
    (h : M^n ≤ (pairCost n + 1) * exp T) : M ≤ threshold n T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h₂ : pairCost n + 1 ≤ 2 * (exp 1 * n * ((n : ℝ) / exp 1)^n) := by
    linarith [factorial_upper hn, pair_le_factorial n]
  have hh : M^n ≤ (threshold n T)^n := by
    apply (h.trans (mul_le_mul_of_nonneg_right h₂ (exp_pos T).le)).trans
    rw [threshold, mul_pow, ← exp_nat_mul, mul_div_cancel₀ _ hn'.ne', exp_add,
      exp_log (by positivity)]
    exact le_of_eq (by ring)
  by_contra! hgt
  have hp : 0 ≤ threshold n T := by unfold threshold; positivity
  exact (pow_lt_pow_left₀ hgt hp hn.ne').not_ge hh

end
end RestrictionMoments
