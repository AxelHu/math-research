import SidonSextics.Sextic

/-! Secant bounds, including finite-difference control via the Cauchy mean value theorem. -/

noncomputable section
open Set
namespace SidonSextics.Coeff
variable (f : Coeff)
variable {x y P : ℝ}

theorem increment (hx : f.start ≤ x) (h : x < y) :
    5*x^5 * (y-x) ≤ f.val y - f.val x ∧ f.val y - f.val x ≤ 7*y^5 * (y-x) := by
  obtain ⟨z, hz, e⟩ := exists_hasDerivAt_eq_slope f.val f.D h
    (fun t _ => (f.diff_val t).continuousAt.continuousWithinAt) (fun t _ => f.diff_val t)
  have hp := zero_le_one.trans (f.start_one.trans hx)
  have bound := f.bounds (hx.trans hz.1.le)
  have lo : 5*x^5 ≤ f.D z :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hz.1.le _) (by norm_num)) bound.1
  have hi : f.D z ≤ 7*y^5 :=
    le_trans bound.2.1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hp.trans hz.1.le) hz.2.le _) (by norm_num))
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp e]
  exact ⟨mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr h.le),
    mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h.le)⟩

theorem increasing (hx : f.start ≤ x) (h : x < y) : 0 < f.val y - f.val x := by
  have hp := zero_lt_one.trans_le (f.start_one.trans hx)
  exact lt_of_lt_of_le (by have := sub_pos.mpr h; positivity) (f.increment hx h).1

theorem half_increment (hx : f.start ≤ x) (h : x < y) :
    y^5 * (y-x) ≤ 16 * (f.val y - f.val ((x+y)/2)) := by
  have hp := zero_le_one.trans (f.start_one.trans hx)
  have hh := (f.increment (x := (x+y)/2) (by linarith) (y := y) (by linarith)).1
  have xy : 0 ≤ y := hp.trans h.le
  have bound := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith : 0 ≤ y/2) (by linarith : y/2 ≤ (x+y)/2) 5)
    (sub_nonneg.mpr h.le)
  have nn : 0 ≤ y^5 * (y-x) := mul_nonneg (by positivity) (sub_nonneg.mpr h.le)
  linarith

theorem lower_increment (hx : f.start ≤ x) (h : x < y) :
    y^5 * (y-x) ≤ 16 * (f.val y - f.val x) := by
  linarith [f.half_increment hx h, f.increasing hx (y := (x+y)/2) (by linarith)]

theorem log_secant (hx : f.start ≤ x) (h : x < y) :
    ∃ z ∈ Ioo x y, f.D y - f.D x = (f.val y - f.val x) * f.G z := by
  obtain ⟨z,hz,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f.D f.E h
    (fun t _ => (f.diff_D t).continuousAt.continuousWithinAt) (fun t _ => f.diff_D t)
    f.val f.D (fun t _ => (f.diff_val t).continuousAt.continuousWithinAt)
    (fun t _ => f.diff_val t)
  refine ⟨z,hz,?_⟩
  unfold G
  rw [← mul_div_assoc, eq_div_iff (f.D_pos (hx.trans hz.1.le)).ne']
  exact e.symm

theorem G_decrease (hx : f.start ≤ x) (h : x < y) (hy : y ≤ P) :
    2 * (y - x) ≤ P^2 * (f.G x - f.G y) := by
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f.G f.G' h
    (fun t ht => (f.diff_G (f.D_pos (hx.trans ht.1))).continuousAt.continuousWithinAt)
    (fun t ht => f.diff_G (f.D_pos (hx.trans ht.1.le)))
  have h₀ := zero_lt_one.trans_le ((f.start_one.trans hx).trans hz.1.le)
  have h₁ := h₀.trans_le (hz.2.le.trans hy)
  have bound : f.G' z ≤ -2/P^2 := by
    apply le_trans (f.bounds (hx.trans hz.1.le)).2.2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_left₀ h₀.le (hz.2.le.trans hy) 2]
  rw [e, div_le_div_iff₀ (sub_pos.mpr h) (by positivity)] at bound
  linarith

end SidonSextics.Coeff
