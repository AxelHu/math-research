import ChainOptima.Obstruction.Tree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The nonnegative part of a three-dimensional real span. The isolated
test points force any nonzero weight on the infinite spine to have a
positive coefficient on the terminal points. -/

noncomputable section
namespace ChainOptima.Obstruction

open Node

def r (n : ℕ) : ℝ := (1/2 : ℝ)^(n+1)

theorem r_pos (n : ℕ) : 0 < r n := pow_pos (by norm_num) _

theorem r_succ (n : ℕ) : r (n+1) = r n / 2 := by
  rw [r,r,pow_succ]
  ring

theorem r_lt (n : ℕ) : r n < 1 :=
  pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero n)

theorem r_anti : StrictAnti r := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [r_succ]
  exact half_lt_self (r_pos n)

theorem r_half (n : ℕ) : r n ≤ 1/2 := (r_anti.antitone (Nat.zero_le n)).trans_eq (by norm_num [r])

theorem r_sum (n : ℕ) : (∑ i ∈ Finset.range (n+1), r i) = 1-r n := by
  induction n with
  | zero => norm_num [r]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,r_succ]
    ring

theorem r_small {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) : ∃ n, b * r n < c := by
  have hp := add_pos_of_nonneg_of_pos hb one_pos
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hc hp) (show (1/2:ℝ) < 1 by norm_num)
  have hh : r n < c/(b+1) := by
    apply lt_trans _ hn
    rw [r,pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (by norm_num) _) (by norm_num)
  exact ⟨n,by linarith only [(lt_div_iff₀ hp).mp hh,r_pos n]⟩

def weight (a b c : ℝ) : Node → ℝ
  | root => a
  | spine i => b * r i
  | leaf i => b * (r i - r i ^ 2) + c * r i
  | test i => r i / 8 * (c - 2*b*r i + a*r i ^ 2)

def Legal (a b c : ℝ) : Prop := ∀ x, 0 ≤ weight a b c x

variable {a b c : ℝ}

theorem Legal.root_nonneg (h : Legal a b c) : 0 ≤ a := h root

theorem Legal.spine_nonneg (h : Legal a b c) : 0 ≤ b := by
  have hh : 0 ≤ b * r 0 := h (spine 0)
  exact nonneg_of_mul_nonneg_left hh (r_pos 0)

theorem Legal.probe (h : Legal a b c) (i : ℕ) : 0 ≤ c - 2*b*r i + a*r i ^ 2 := by
  have hh : 0 ≤ r i / 8 * (c - 2*b*r i + a*r i ^ 2) := h (test i)
  exact nonneg_of_mul_nonneg_right hh (div_pos (r_pos i) (by norm_num))

theorem Legal.leaf_nonneg (h : Legal a b c) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨i,hi⟩ := r_small h.root_nonneg (neg_pos.mpr hc)
  have hh := mul_le_mul_of_nonneg_left (r_lt i).le (mul_nonneg h.root_nonneg (r_pos i).le)
  linarith only [hi,hh,h.probe i,mul_nonneg h.spine_nonneg (r_pos i).le]

theorem Legal.spine_zero (h : Legal a b c) (hc : c = 0) : b = 0 := by
  by_contra hb
  obtain ⟨i,hi⟩ := r_small h.root_nonneg (lt_of_le_of_ne h.spine_nonneg (Ne.symm hb))
  have hh := mul_lt_mul_of_pos_right hi (r_pos i)
  linarith only [hh,h.probe i,hc,mul_nonneg h.spine_nonneg (r_pos i).le]

theorem Legal.of_tests (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ i, 0 ≤ c - 2*b*r i + a*r i ^ 2) : Legal a b c := by
  intro x
  cases x with
  | root => exact ha
  | spine i => exact mul_nonneg hb (r_pos i).le
  | leaf i =>
    have he : r i ^ 2 ≤ r i := by
      rw [pow_two]
      exact mul_le_of_le_one_right (r_pos i).le (r_lt i).le
    exact add_nonneg (mul_nonneg hb (sub_nonneg.mpr he)) (mul_nonneg hc (r_pos i).le)
  | test i => exact mul_nonneg (div_nonneg (r_pos i).le (by norm_num)) (ht i)

theorem legal_curve (hb : 0 ≤ b) : Legal 1 b (b^2) := by
  apply Legal.of_tests zero_le_one hb (sq_nonneg _)
  intro i
  linarith only [sq_nonneg (b-r i)]

end ChainOptima.Obstruction
