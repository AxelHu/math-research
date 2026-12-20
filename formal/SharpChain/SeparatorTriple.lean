import SharpChain.SeparatorEdit

/-! In a near-minimal path any three successive interior entries
include a small one. Opposite perturbations avoid a choice of sign. -/

namespace SharpChain.Separation

variable {d i : ℕ} {h x : ℕ → ℝ}

theorem Near.no_four (H : Near d h x) (hi : i+5 ≤ d)
    (hu : small/2 ≤ x (i+1)) (hv : small ≤ x (i+2))
    (hw : small ≤ x (i+3)) (ht : small/2 ≤ x (i+4)) : False := by
  have hs : 0 ≤ small := by norm_num [small]
  have hp := H.edit_four hi (x (i+1)+small/2) (x (i+2)-small)
    (x (i+3)+small) (x (i+4)-small/2)
    (add_nonneg (H.pos _) (div_nonneg hs (by norm_num))) (sub_nonneg.mpr hv)
    (add_nonneg (H.pos _) hs) (sub_nonneg.mpr ht)
  have hn := H.edit_four hi (x (i+1)-small/2) (x (i+2)+small)
    (x (i+3)-small) (x (i+4)+small/2)
    (sub_nonneg.mpr hu) (add_nonneg (H.pos _) hs)
    (sub_nonneg.mpr hw) (add_nonneg (H.pos _) (div_nonneg hs (by norm_num)))
  unfold arc step small at hp hn
  linarith only [hp,hn,c_ub (H.cap (i+1)),c_ub (H.cap (i+2)),c_ub (H.cap (i+3)),
    c_ub (H.cap (i+4)),g_lb (H.cap (i+1)) (H.cap (i+2)),
    g_lb (H.cap (i+2)) (H.cap (i+3)),g_lb (H.cap (i+3)) (H.cap (i+4))]

theorem Near.no_three (H : Near d h x) (hi : i+4 ≤ d)
    (hu : small < x (i+1)) (hv : small < x (i+2)) (hw : small < x (i+3)) :
    False := by
  have hl : x i ≤ small/2 := by
    cases i with
    | zero => rw [H.left]; norm_num [small]
    | succ j =>
      by_contra! hn
      exact H.no_four (i := j) hi hn.le hu.le hv.le
        (le_trans (half_le_self (by norm_num [small])) hw.le)
  have hr : x (i+4) ≤ small/2 := by
    rcases hi.eq_or_lt with he|he
    · rw [he, H.right]
      norm_num [small]
    by_contra! hn
    exact H.no_four he (le_trans (half_le_self (by norm_num [small])) hu.le) hv.le hw.le hn.le
  have hl' := (mul_le_mul_of_nonneg_right (g_ub (H.nonneg i) (H.nonneg (i+1)))
    (H.pos i)).trans (mul_le_mul_of_nonneg_left hl (by norm_num))
  have hr' := (mul_le_mul_of_nonneg_right (g_ub (H.nonneg (i+3)) (H.nonneg (i+4)))
    (H.pos (i+4))).trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  have cu : 36/100 ≤ 2*g (h (i+1)) (h (i+2)) - c (h (i+1)) := by
    linarith only [g_lb (H.cap (i+1)) (H.cap (i+2)),c_ub (H.cap (i+1))]
  have cw : 36/100 ≤ 2*g (h (i+2)) (h (i+3)) - c (h (i+3)) := by
    linarith only [g_lb (H.cap (i+2)) (H.cap (i+3)),c_ub (H.cap (i+3))]
  have cv : 43/100 ≤ c (h (i+2)) - (c (h (i+1)) + c (h (i+3)))/4 := by
    linarith only [c_lb (h (i+2)),c_ub (H.cap (i+1)),c_ub (H.cap (i+3))]
  have scale : 13/50 * small ≤
      (2*g (h (i+1)) (h (i+2))-c (h (i+1))) * x (i+1) +
      (2*g (h (i+2)) (h (i+3))-c (h (i+3))) * x (i+3) +
      (c (h (i+2)) - (c (h (i+1)) + c (h (i+3)))/4) * x (i+2) -
      g (h i) (h (i+1))*x i - g (h (i+3)) (h (i+4))*x (i+4) := by
    linarith only [mul_le_mul_of_nonneg_right cu (H.pos (i+1)),
      mul_le_mul_of_nonneg_right cv (H.pos (i+2)),mul_le_mul_of_nonneg_right cw (H.pos (i+3)),
      hu,hv,hw,hl',hr']
  have gain := mul_le_mul_of_nonneg_right scale (H.pos (i+2))
  have he := H.edit_three hi (x (i+1) + x (i+2)/2) 0 (x (i+3) + x (i+2)/2)
    (add_nonneg (H.pos _) (div_nonneg (H.pos _) (by norm_num))) le_rfl
    (add_nonneg (H.pos _) (div_nonneg (H.pos _) (by norm_num)))
  unfold arcThree step at he
  unfold small at gain hv
  linarith only [he,gain,hv]

end SharpChain.Separation
