import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A binary entropy comparison with an explicit gap

The two optimal weights are proportional to the exponential of twice the
corresponding input. For a weight below one quarter of its optimum, use
the logarithm tangent bound at half the optimum to retain a definite gap.
-/

noncomputable section

open Real

namespace EntropySubgroups.Profile

/-- Half the logarithm of the sum of the two entropy powers. -/
def bench (u v : ℝ) : ℝ := log (exp (2*u) + exp (2*v)) / 2

/-- Weighted input entropy plus half the entropy of the weights. -/
def blend (u v a b : ℝ) : ℝ := a * (u - log a / 2) + b * (v - log b / 2)

private def share (u v : ℝ) : ℝ := exp (2*u) / (exp (2*u) + exp (2*v))

private theorem share_pos (u v : ℝ) : 0 < share u v := by
  unfold share
  positivity

private theorem share_sum (u v : ℝ) : share u v + share v u = 1 := by
  unfold share
  rw [add_comm (exp (2*v)), ← add_div, div_self (by positivity)]

private theorem share_lower (u v : ℝ) : exp (-(2*|u-v|)) / 2 ≤ share u v := by
  have h₁ : exp (-(2*|u-v|)) * exp (2*u) ≤ exp (2*u) :=
    mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (by linarith [abs_nonneg (u-v)]))
  have h₂ : exp (-(2*|u-v|)) * exp (2*v) ≤ exp (2*u) := by
    rw [← exp_add, exp_le_exp]
    linarith only [neg_le_abs (u-v)]
  unfold share
  rw [div_le_div_iff₀ (by norm_num) (by positivity), mul_add]
  linarith only [h₁, h₂]

private theorem share_log (u v : ℝ) : log (share u v) = 2*u - 2*bench u v := by
  rw [share, log_div (by positivity) (by positivity), log_exp, bench]
  ring

variable {u v a b q : ℝ}

private theorem tangent (ha : 0 < a) (hq : 0 < q) : a * log (q/a) ≤ q - a := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hq ha)) ha.le
  rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h

private theorem tangent_small (ha : 0 < a) (hq : 0 < q) (hs : a ≤ q/4) :
    a * log (q/a) + q/4 ≤ q - a := by
  have h := tangent ha (by positivity : 0 < q/2)
  have hl := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)) ha.le
  rw [show q/a = 2 * (q/2/a) by ring, log_mul (by norm_num) (by positivity), mul_add]
  linarith only [h, hl, hs]

private theorem blend_identity (u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    2 * (blend u v a b - bench u v) =
      a * log (share u v / a) + b * log (share v u / b) := by
  have hv : bench v u = bench u v := by rw [bench, bench, add_comm]
  rw [blend, log_div (share_pos _ _).ne' ha.ne', log_div (share_pos _ _).ne' hb.ne',
    share_log, share_log, hv]
  linarith only [congrArg (fun x => x * bench u v) hab]

theorem blend_le (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    blend u v a b ≤ bench u v := by
  linarith only [blend_identity u v ha hb hab, share_sum u v, hab,
    tangent ha (share_pos u v), tangent hb (share_pos v u)]

theorem blend_gap (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hsmall : min a b ≤ exp (-(2*|u-v|))/8) :
    blend u v a b + exp (-(2*|u-v|))/32 ≤ bench u v := by
  have he := blend_identity u v ha hb hab
  have hs := share_sum u v
  rcases min_le_iff.mp hsmall with h | h
  · have hl := share_lower u v
    have hm := tangent_small ha (share_pos u v) (by linarith only [h, hl])
    linarith only [he, hs, hab, hl, hm, tangent hb (share_pos v u), ha, h]
  · have hl := share_lower v u
    rw [abs_sub_comm v u] at hl
    have hm := tangent_small hb (share_pos v u) (by linarith only [h, hl])
    linarith only [he, hs, hab, hl, hm, tangent ha (share_pos u v), hb, h]

theorem max_gap (u v : ℝ) : max u v + exp (-(2*|u-v|))/4 ≤ bench u v := by
  have hs := share_sum u v
  have hv : bench v u = bench u v := by rw [bench, bench, add_comm]
  rw [← le_sub_iff_add_le]
  apply max_le
  · have hl := share_lower v u
    rw [abs_sub_comm v u] at hl
    linarith only [hs, hl, share_log u v, log_le_sub_one_of_pos (share_pos u v)]
  · linarith only [hs, hv, share_lower u v, share_log v u, log_le_sub_one_of_pos (share_pos v u)]

end EntropySubgroups.Profile
