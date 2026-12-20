import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The common window and the precision budget -/

namespace SparseReturns
noncomputable section

open Real

def side (T : ℝ) := ⌊exp T⌋₊
def resolution (T : ℝ) : ℕ := 2^⌈T⌉₊
def count (T : ℝ) := ⌈4*exp (T/24)⌉₊

variable {T x y : ℝ} {m h : ℕ}

theorem side_pos (hT : 100 ≤ T) : 0 < side T := by
  unfold side
  apply Nat.floor_pos.mpr
  exact le_trans (by linarith : 1 ≤ T+1) (Real.add_one_le_exp T)

theorem side_big (hT : 100 ≤ T) : exp (T/2) < side T := by
  have h : 2 ≤ exp (T/2) := (show 2 ≤ T/2+1 by linarith).trans (add_one_le_exp _)
  have he : exp (T/2)+1 ≤ exp T := by
    nth_rw 1 [show exp T = exp (T/2) * exp (T/2) by rw [← exp_add]; ring_nf]
    nlinarith
  unfold side
  linarith [Nat.lt_floor_add_one (exp T)]

theorem resolution_big (T : ℝ) : exp (T/2) ≤ resolution T := by
  unfold resolution
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_log (by norm_num : (0:ℝ)<2),
    ← Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  apply Real.exp_le_exp.mpr
  have h₁ : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have h₂ := (Nat.le_ceil T)
  nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) ⌈T⌉₊)]

theorem count_small (hT : 100 ≤ T) : (count T:ℝ) ≤ exp (T/12) := by
  have he : 5 ≤ exp (T/24) :=
    (show 5 ≤ T/24+1 by linarith).trans (add_one_le_exp _)
  have hc : (count T:ℝ) < 4*exp (T/24)+1 := Nat.ceil_lt_add_one (by positivity)
  have h : exp (T/12) = exp (T/24) * exp (T/24) := by rw [← exp_add]; ring_nf
  rw [h]
  nlinarith

theorem orbit_error (hT : 100 ≤ T) (hx : |x-y| ≤ exp (-5*exp T)) :
    6^(2*side T)*|x-y| ≤ exp (-(T/2)) := by
  have h6 : (6:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6) h6 (2*side T)
  refine (mul_le_mul hpow hx (abs_nonneg _) (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have hs : (side T:ℝ) ≤ exp T := Nat.floor_le (by positivity)
  push_cast
  linarith [Real.add_one_le_exp T]

theorem within_tolerance (hT : 100 ≤ T) (hh : (h:ℝ) ≤ T/50)
    (hm : (m:ℝ) ≤ exp (T/6)) (hx : |x-y| ≤ exp (-5*exp T)) :
    (m:ℝ)*((2:ℝ)^h*(2*(6^(2*side T)*|x-y|)+1/resolution T)) < 1 := by
  have hr : (1:ℝ)/resolution T ≤ exp (-(T/2)) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) (resolution_big T)
  have hu : 2*(6^(2*side T)*|x-y|)+1/resolution T ≤ 3*exp (-(T/2)) := by
    linarith [orbit_error hT hx]
  have hpow : (2:ℝ)^h ≤ exp (T/50) := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    refine (pow_le_pow_left₀ (by norm_num) h2 h).trans ?_
    rw [← exp_nat_mul, mul_one]
    exact exp_le_exp.mpr hh
  have h3 : 3 ≤ exp (T/4) := (show 3 ≤ T/4+1 by linarith).trans (add_one_le_exp _)
  refine lt_of_le_of_lt (mul_le_mul hm
    (mul_le_mul hpow (hu.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← exp_add, ← exp_add, ← exp_add, Real.exp_lt_one_iff]
  linarith

end
end SparseReturns
