import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise estimates for the killed walk

A physical interval of width W is rescaled to [0,π]. The variable
x here is a rescaled increment. All errors are integrable with
only a second moment. The positive remainder is retained.
-/

namespace CriticalAbsorption

open Real

noncomputable section

def thirdCost (x : ℝ) : ℝ := x^2 * min |x| 1

def fourthGain (x : ℝ) : ℝ := x^2 * (min |x| 1)^2

def cutCos (x : ℝ) : ℝ := if |x| ≤ π then cos x else 0

def cutSin (x : ℝ) : ℝ := if |x| ≤ π then sin x else 0

theorem thirdCost_bounds (x : ℝ) : 0 ≤ thirdCost x ∧ thirdCost x ≤ x^2 := by
  unfold thirdCost
  exact ⟨by positivity, mul_le_of_le_one_right (sq_nonneg _) (min_le_right _ _)⟩

theorem fourthGain_bounds (x : ℝ) : 0 ≤ fourthGain x ∧ fourthGain x ≤ x^2 := by
  unfold fourthGain
  exact ⟨by positivity, mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (by positivity) (min_le_right _ _))⟩

theorem sin_linear {x : ℝ} (hx : |x| ≤ 1) : |x|/2 ≤ |sin x| := by
  have hp : (1 : ℝ)/2 ≤ 2 / π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  apply le_trans _ (mul_abs_le_abs_sin (show |x| ≤ π/2 by linarith [pi_gt_three]))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

private theorem half_sine_fourth {x : ℝ} (hx : |x| ≤ π) :
    sin (x/2) ^ 2 ≤ (x/2)^2 * (1 - (x/8)^2) := by
  have h1 : sin (x/4)^2 ≤ (x/4)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (abs_sin_le_abs (x := x/4)) 2
  have h2 : (x/8)^2 ≤ sin (x/4)^2 := by
    have hb : |x/4| ≤ 1 := by rw [abs_div]; norm_num; linarith [pi_lt_four]
    have he : |x/8| = |x/4| / 2 := by rw [abs_div, abs_div]; norm_num; ring
    have h := he.trans_le (sin_linear hb)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h3 : cos (x/4)^2 ≤ 1 - (x/8)^2 := by linarith [sin_sq_add_cos_sq (x/4)]
  rw [show x/2 = 2 * (x/4) by ring, sin_two_mul, mul_pow, mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h3
    (sq_nonneg _) (by positivity)

theorem cutCos_lower (x : ℝ) :
    1 - x^2/2 + fourthGain x / 128 ≤ cutCos x := by
  unfold cutCos
  split
  next hx =>
    have hs := half_sine_fourth hx
    have hc : cos x = 1 - 2 * sin (x/2)^2 := by
      calc
        _ = cos (2 * (x/2)) := by congr 1; ring
        _ = _ := by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq (x/2)]
    have hr : fourthGain x ≤ x^2 * x^2 := by
      unfold fourthGain
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : 0 ≤ min |x| 1)
        (min_le_left _ _) 2
    nlinarith
  next hx =>
    have ht : 3 < |x| := pi_gt_three.trans (not_le.mp hx)
    have hs : 9 < x^2 := by nlinarith [sq_abs x]
    linarith [(fourthGain_bounds x).2]

theorem cutSin_error (x : ℝ) : |cutSin x - x| ≤ 2 * thirdCost x := by
  by_cases hx : |x| ≤ 1
  · have hp : |x| ≤ π := by linarith [pi_gt_three]
    rw [cutSin, if_pos hp, thirdCost, min_eq_left hx]
    have h : |sin x - x| ≤ |x|^3 / 4 := by
      rcases le_or_gt 0 x with h | h
      · obtain rfl | h := h.eq_or_lt
        · norm_num
        rw [abs_of_nonpos (sub_nonpos.mpr (sin_le h.le)), abs_of_pos h]
        rw [abs_of_pos h] at hx
        linarith [sin_gt_sub_cube h hx]
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_sin h.le)), abs_of_neg h]
        rw [abs_of_neg h] at hx
        have hh := sin_gt_sub_cube (neg_pos.mpr h) hx
        rw [sin_neg] at hh
        linarith
    apply h.trans
    rw [pow_succ, sq_abs]
    nlinarith [mul_nonneg (sq_nonneg x) (abs_nonneg x)]
  · have hp : 1 ≤ |x| := (not_le.mp hx).le
    have hs : |cutSin x| ≤ 1 := by
      unfold cutSin
      split
      · exact abs_sin_le_one _
      · norm_num
    rw [thirdCost, min_eq_right hp, mul_one]
    apply (abs_sub _ _).trans
    nlinarith [sq_abs x]

theorem cutCos_error (x : ℝ) : |x * cutCos x - x| ≤ 2 * thirdCost x := by
  have hs : cutCos x ≤ 1 := by
    unfold cutCos
    split
    · exact cos_le_one _
    · norm_num
  rw [← mul_sub_one, abs_mul, abs_of_nonpos (sub_nonpos.mpr hs), thirdCost]
  rcases le_total |x| 1 with hx | hx
  · rw [min_eq_left hx, mul_comm (x^2)]
    have hp : -(cutCos x - 1) ≤ 2*x^2 := by
      linarith [cutCos_lower x, (fourthGain_bounds x).1, sq_nonneg x]
    linarith [mul_le_mul_of_nonneg_left hp (abs_nonneg x)]
  · rw [min_eq_right hx, mul_one]
    have hp : -1 ≤ cutCos x := by
      unfold cutCos
      split
      · exact neg_one_le_cos _
      · norm_num
    nlinarith [sq_abs x, mul_nonneg (abs_nonneg x)
      (show 0 ≤ 1 + cutCos x by linarith)]

end

end CriticalAbsorption
