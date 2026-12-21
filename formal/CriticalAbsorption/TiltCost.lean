import CriticalAbsorption.Wave

/-!
# Cost of removing marks and tilting the cosine

The truncated function is zero outside the entire displacement
range relevant for the killed transition.
-/

namespace CriticalAbsorption

open Real Set

theorem cutCos_abs (x : ℝ) : |cutCos x| ≤ 1 := by
  unfold cutCos
  split
  · exact abs_cos_le_one _
  · norm_num

theorem cutSin_abs (x : ℝ) : |cutSin x| ≤ 1 := by
  unfold cutSin
  split
  · exact abs_sin_le_one _
  · norm_num

theorem mark_cosine {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    1 - x^2/2 + fourthGain x / 128 - (1 - g) ≤ g * cutCos x := by
  have h := mul_le_of_le_one_right (sub_nonneg.mpr hg.2)
    ((le_abs_self _).trans (cutCos_abs x))
  linarith [cutCos_lower x]

theorem mark_cosine_error {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |x * (g * cutCos x) - x| ≤ 2 * thirdCost x + 4 * (1 - g) := by
  have hb : |x * cutCos x| ≤ 4 := by
    by_cases hx : |x| ≤ π
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (cutCos_abs x)).trans
        (hx.trans pi_lt_four.le)
    · rw [cutCos, if_neg hx, mul_zero, abs_zero]
      norm_num
  rw [show x * (g * cutCos x) - x =
    (x * cutCos x - x) + (g - 1) * (x * cutCos x) by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add (cutCos_error x)
  rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hg.2)]
  linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hg.2)]

private theorem mark_exp_error {g t : ℝ} (hg : g ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 1/4) (x : ℝ) :
    |(exp (t*x) - 1 - t*x) * (g * cutCos x)| ≤ t^2 * x^2 := by
  by_cases hx : |x| ≤ π
  · have htx : |t*x| ≤ 1 := by
      rw [abs_mul]
      nlinarith [pi_lt_four, abs_nonneg t, abs_nonneg x]
    have hg0 : |g * cutCos x| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hg.1]
      exact mul_le_one₀ hg.2 (abs_nonneg _) (cutCos_abs _)
    rw [abs_mul, ← mul_pow]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg0).trans
      (abs_exp_sub_one_sub_id_le htx)
  · rw [cutCos, if_neg hx, mul_zero, mul_zero, abs_zero]
    positivity

theorem cosinePart_lower {g t : ℝ} (hg : g ∈ Icc (0 : ℝ) 1)
    (ht : |t| ≤ 1/4) (x : ℝ) :
    1 - x^2/2 + fourthGain x / 128 - (1-g) + t*x -
      |t| * (2 * thirdCost x + 4 * (1-g)) - t^2*x^2 ≤ cosinePart g t x := by
  have herr := neg_le_of_abs_le (mark_exp_error hg ht x)
  have hlin := neg_le_of_abs_le (show |t * (x * (g * cutCos x) - x)| ≤
      |t| * (2 * thirdCost x + 4 * (1 - g)) by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mark_cosine_error hg _) (abs_nonneg _))
  unfold cosinePart
  linarith only [mark_cosine hg x, herr, hlin]

theorem sinePart_abs {g t : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1/4)
    (x : ℝ) : |sinePart g t x| ≤ exp 1 := by
  by_cases hx : |x| ≤ π
  · have htx : t*x ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      nlinarith [pi_lt_four, abs_nonneg t, abs_nonneg x]
    rw [sinePart, abs_mul, abs_mul, abs_of_nonneg hg.1, abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_of_le_one_left (by positivity) hg.2)
    exact (mul_le_of_le_one_right (exp_pos _).le (cutSin_abs x)).trans (exp_le_exp.mpr htx)
  · rw [sinePart, cutSin, if_neg hx, mul_zero, mul_zero, abs_zero]
    exact (exp_pos _).le

theorem cosinePart_abs {g t : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (ht : |t| ≤ 1/4)
    (x : ℝ) : |cosinePart g t x| ≤ exp 1 := by
  by_cases hx : |x| ≤ π
  · have htx : t*x ≤ 1 := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      nlinarith [pi_lt_four, abs_nonneg t, abs_nonneg x]
    rw [cosinePart, abs_mul, abs_mul, abs_of_nonneg hg.1, abs_of_pos (exp_pos _)]
    apply le_trans (mul_le_of_le_one_left (by positivity) hg.2)
    exact (mul_le_of_le_one_right (exp_pos _).le (cutCos_abs x)).trans (exp_le_exp.mpr htx)
  · rw [cosinePart, cutCos, if_neg hx, mul_zero, mul_zero, abs_zero]
    exact (exp_pos _).le

end CriticalAbsorption
