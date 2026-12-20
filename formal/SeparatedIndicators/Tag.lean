import SeparatedIndicators.Box

/-!
Adding a distant label to a singleton. Changing the assignment
back to the first label increases the objective. The value of the
membership pattern increases by a definite cubic amount.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle

theorem tag_assignment {u x a b : ℝ} (hu : 0 < u) (hx : 0 ≤ x)
    (hs : x ≤ u/8) (ha : 0 ≤ a) (hb : b ≤ 3) :
    a^2+b^2 < (a+u)^2+(b-x*u)^2 := by
  have hm : b*(x*u) ≤ 3*(u/8*u) := by
    refine (mul_le_mul_of_nonneg_right hb (mul_nonneg hx hu.le)).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hu.le) (by norm_num)
  linarith only [hm,sq_nonneg (x*u),mul_nonneg ha hu.le,sq_pos_of_pos hu]

theorem tag_scale {u w x : ℝ} (hu : 0 < u) (hw : 414/1000 ≤ w)
    (h : u/8 < x) : u/20 < w*x := by
  have hh : 0 ≤ x := by linarith only [hu,h]
  linarith only [mul_le_mul_of_nonneg_right hw hh,h,hu]

theorem tag_gain {u x : ℝ} (hu : 0 ≤ u)
    (hx : u/20 ≤ x) (hl : x ≤ 1) :
    u^3/1200 ≤ u*(Real.sqrt (1+x^2)-1) := by
  have h0 : 0 ≤ x := by linarith only [hu,hx]
  have hs := Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)
  have hr : 1 ≤ Real.sqrt (1+x^2) := by
    nlinarith only [hs,sq_nonneg x,Real.sqrt_nonneg (1+x^2)]
  have hb : Real.sqrt (1+x^2) ≤ 2 := by
    nlinarith only [hs,Real.sqrt_nonneg (1+x^2),
      mul_nonneg (sub_nonneg.mpr hl) (add_nonneg zero_le_one h0)]
  have he : u^2/1200 ≤ Real.sqrt (1+x^2)-1 := by
    linarith only [hs,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hr),
      mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+u/20 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hu]

theorem tagged_lower {C L r : ℝ} (hc : 0 < C)
    (h : C+r/1200 ≤ L) : C+r/600 ≤ L^2/C := by
  rw [le_div_iff₀ hc]
  linarith only [mul_le_mul_of_nonneg_left h hc.le,sq_nonneg (L-C)]

end SeparatedIndicators.Obstacle
