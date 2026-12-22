import EntropySecondOrder.Splice

/-!
# Strict comparison of splice powers above 63

The ratio of the power at c to the one at 63 is constant up to 63
and strictly increasing afterwards when c is larger than 63.
-/

noncomputable section

namespace EntropySecondOrder
variable {c x y : ℝ}

private theorem ratio_middle (hx : 63 ≤ x) (h : x < y) (hy : y ≤ c) :
    splice c x / splice 63 x < splice c y / splice 63 y := by
  have h₁ : 1 < x := by linarith
  have h₂ : 63 < y := hx.trans_lt h
  rw [div_lt_div_iff₀ (splice_pos (by norm_num : (1:ℝ)<63) h₁)
    (splice_pos (by norm_num) (h₁.trans h)),splice_low (h.le.trans hy),
    splice_low hy,splice_high (by norm_num : (0:ℝ)<63) hx,splice_high (by norm_num) h₂.le]
  have hp := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))
      (mul_nonneg (sub_nonneg.mpr (h₁.trans h).le) (sub_nonneg.mpr hx)))
  linarith only [hp]

private theorem ratio_high (hc : 63 < c) (hx : c ≤ x) (h : x < y) :
    splice c x / splice 63 x < splice c y / splice 63 y := by
  have h₁ : 1 < c := by linarith
  have h₀ := zero_lt_one.trans h₁
  have h₂ := h₁.trans_le hx
  rw [div_lt_div_iff₀ (splice_pos (by norm_num : (1:ℝ)<63) h₂)
    (splice_pos (by norm_num) (h₂.trans h)),splice_high h₀ hx,
    splice_high h₀ (hx.trans h.le),splice_high (by norm_num) (hc.le.trans hx),
    splice_high (by norm_num) ((hc.le.trans hx).trans h.le)]
  have hp := mul_pos (sub_pos.mpr h₁)
    (mul_pos (sub_pos.mpr hc) (sub_pos.mpr (sq_lt_sq' (by linarith : -y < x) h)))
  field_simp
  linarith only [hp]

private theorem ratio_above (hc : 63 < c) (hx : 63 ≤ x) (h : x < y) :
    splice c x / splice 63 x < splice c y / splice 63 y := by
  by_cases h₁ : y ≤ c
  · exact ratio_middle hx h h₁
  rcases le_or_gt c x with h₂|h₂
  · exact ratio_high hc h₂ h
  exact (ratio_middle hx h₂ le_rfl).trans (ratio_high hc le_rfl (lt_of_not_ge h₁))

theorem ratio_strict (hc : 63 < c) (hx : 1 < x) (h : x < y) (hy : 63 < y) :
    splice c x / splice 63 x < splice c y / splice 63 y := by
  rcases le_or_gt 63 x with ht|ht
  · exact ratio_above hc ht h
  have he (z : ℝ) (hz : 1 < z) (hu : z ≤ 63) : splice c z / splice 63 z = 1 := by
    rw [splice_low (hu.trans hc.le), splice_low hu, div_self]
    exact pow_ne_zero _ (sub_pos.mpr hz).ne'
  have hh := ratio_above hc le_rfl hy
  rw [he 63 (by norm_num) le_rfl] at hh
  rw [he x hx ht.le]
  exact hh

end EntropySecondOrder
