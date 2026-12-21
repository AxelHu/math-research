import CriticalAbsorption.Remainder

/-!
# The tilted sine test

The mark g can be zero for a discarded family, one for an allowed
family or any fractional retention weight. The angle variable x
is the displacement after rescaling the corridor to [0,π].
-/

namespace CriticalAbsorption

open Real Set

noncomputable section

def sinePart (g t x : ℝ) := g * (exp (t*x) * cutSin x)

def cosinePart (g t x : ℝ) := g * (exp (t*x) * cutCos x)

def wave (t y : ℝ) := exp (t*y) * sin y

def survivingWave (t y : ℝ) := if y ∈ Icc (0 : ℝ) π then wave t y else 0

theorem wave_nonneg (t : ℝ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) π) :
    0 ≤ wave t y :=
  mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)

theorem surviving_nonneg (t y : ℝ) : 0 ≤ survivingWave t y := by
  unfold survivingWave
  split
  · exact wave_nonneg _ ‹_›
  · exact le_rfl

theorem killed_comparison {g y : ℝ} (hg : 0 ≤ g) (hy : y ∈ Icc (0 : ℝ) π) (x t : ℝ) :
    wave t y * cosinePart g t x + (exp (t*y)*cos y) * sinePart g t x ≤
      g * survivingWave t (y+x) := by
  by_cases hx : |x| ≤ π
  · have he : wave t y * cosinePart g t x + (exp (t*y)*cos y) * sinePart g t x =
        g * wave t (y+x) := by
      unfold wave sinePart cosinePart cutSin cutCos
      rw [if_pos hx, if_pos hx, mul_add t, exp_add, sin_add]
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hg
    unfold survivingWave
    split
    · exact le_rfl
    next hout =>
      unfold wave
      apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      rcases lt_or_ge (y+x) 0 with hn | hn
      · have hs := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hn.le)
          (show -(y+x) ≤ π by linarith [hy.1, (abs_le.mp hx).1])
        rw [sin_neg] at hs
        linarith
      · have hπ : π < y+x := lt_of_not_ge (fun h ↦ hout ⟨hn, h⟩)
        have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hπ.le)
          (show y+x-π ≤ π by linarith [hy.2, (abs_le.mp hx).2])
        rw [sin_sub, cos_pi, sin_pi] at hs
        linarith
  · simp only [cosinePart, sinePart, cutCos, cutSin, if_neg hx, mul_zero, add_zero]
    exact mul_nonneg hg (surviving_nonneg _ _)

theorem sinePart_error {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    |sinePart g 0 x - x| ≤ 2 * thirdCost x + (1 - g) := by
  have hc : |cutSin x| ≤ 1 := by
    unfold cutSin
    split
    · exact abs_sin_le_one _
    · norm_num
  rw [sinePart, zero_mul, exp_zero, one_mul,
    show g * cutSin x - x = (cutSin x - x) + (g - 1) * cutSin x by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add (cutSin_error x)
  rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hg.2)]
  exact (mul_le_of_le_one_right (by linarith [hg.2]) hc).trans_eq (by ring)

theorem cutSin_sign {x : ℝ} (hx : |x| ≤ π) :
    0 ≤ x * sin x := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h (sin_nonneg_of_nonneg_of_le_pi h (le_trans (le_abs_self _) hx))
  · have hs := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
      (le_trans (neg_le_abs _) hx)
    rw [sin_neg] at hs
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

private theorem slope_inside {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 4)
    (hx : |x| ≤ 1) :
    t / 4 * x^2 ≤ (exp (t*x)-1) * sin x := by
  have hsmall : |t*x| ≤ 1/4 := by
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_of_le_one_right ht hx).trans ht'
  have herr := abs_exp_sub_one_sub_id_le (show |t*x| ≤ 1 by linarith)
  have he : |t*x|/2 ≤ |exp (t*x)-1| := by
    have h := (abs_sub_abs_le_abs_sub (t*x) (exp (t*x)-1)).trans
      ((abs_sub_comm _ _).trans_le herr)
    nlinarith [abs_nonneg (t*x), sq_abs (t*x)]
  have hs : 0 ≤ (exp (t*x)-1) * sin x := by
    rcases le_total 0 x with h | h
    · exact mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ht h)))
        (sin_nonneg_of_nonneg_of_le_pi h (by linarith [le_abs_self x, pi_gt_three]))
    · have hh := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
        (show -x ≤ π by linarith [neg_le_abs x, pi_gt_three])
      rw [sin_neg] at hh
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht h)))
        (by linarith)
  rw [← abs_of_nonneg hs, abs_mul]
  apply le_trans _ (mul_le_mul he (sin_linear hx) (by positivity) (abs_nonneg _))
  rw [abs_mul, abs_of_nonneg ht]
  nlinarith [congrArg (fun a : ℝ ↦ t * a) (sq_abs x)]

private theorem slope_outside {x t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (exp (t*x)-1) * cutSin x := by
  unfold cutSin
  split
  next hx =>
    rcases le_total 0 x with h | h
    · exact mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ht h)))
        (sin_nonneg_of_nonneg_of_le_pi h ((le_abs_self _).trans hx))
    · have hh := sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h) ((neg_le_abs _).trans hx)
      rw [sin_neg] at hh
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht h)))
        (by linarith)
  next => simp

theorem sinePart_increase {g t : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1/4) (x : ℝ) :
    t / 4 * (x^2 - thirdCost x - (1-g)) ≤ sinePart g t x - sinePart g 0 x := by
  rw [sinePart, sinePart, zero_mul, exp_zero, ← mul_sub, ← sub_mul]
  rcases le_total |x| 1 with hx | hx
  · have hb : x^2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
    rw [cutSin, if_pos (show |x| ≤ π by linarith [pi_gt_three])]
    apply le_trans _ (mul_le_mul_of_nonneg_left (slope_inside ht ht' hx) hg.1)
    have ha : x^2 - thirdCost x - (1-g) ≤ g * x^2 := by
      nlinarith [(thirdCost_bounds x).1, mul_nonneg (sub_nonneg.mpr hg.2) (sub_nonneg.mpr hb)]
    linarith [mul_le_mul_of_nonneg_left ha ht]
  · rw [thirdCost, min_eq_right hx, mul_one]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hg.2]))
      (mul_nonneg hg.1 (slope_outside ht))

theorem sinePart_decrease {g t : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t)
    (ht' : t ≤ 1/4) (x : ℝ) :
    t / 4 * (x^2 - thirdCost x - (1-g)) ≤ sinePart g 0 x - sinePart g (-t) x := by
  have hh := sinePart_increase hg ht ht' (-x)
  have he : cutSin (-x) = -cutSin x := by
    unfold cutSin
    rw [abs_neg, sin_neg]
    split <;> simp
  simp only [neg_sq, thirdCost, abs_neg, sinePart, he, mul_neg, zero_mul, neg_zero, exp_zero] at hh
  simp only [sinePart, neg_mul, zero_mul, exp_zero, thirdCost]
  linarith

end

end CriticalAbsorption
