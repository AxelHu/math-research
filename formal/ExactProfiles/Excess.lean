import ExactProfiles.Curve

/-! Identification of the open interval of strict excess and its unique
maximizer from the two critical estimates. -/

namespace ExactProfiles

variable {F B : ℝ → ℝ} {D r s t : ℝ}

theorem before_turn (hB : Corner B D r s) (hF : Corner F D r t)
    (hr : r < D) (hs : 0 < s) (hst : s < t)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ (D-r)/t) :
    B c - F c = (t-s)*c := by
  have ht := hs.trans hst
  have hx : r ≤ D - t*c := by linarith [(le_div_iff₀ ht).mp hc']
  have hy : r ≤ D - s*c := by linarith [mul_le_mul_of_nonneg_right hst.le hc]
  rw [hB.formula hr hs hc, hF.formula hr ht hc, max_eq_right hx, max_eq_right hy]
  ring

theorem after_turn (hB : Corner B D r s) (hF : Corner F D r t)
    (hr : r < D) (hs : 0 < s) (hst : s < t)
    {c : ℝ} (hc : (D-r)/t ≤ c) :
    B c - F c = max 0 (D-r-s*c) := by
  have ht := hs.trans hst
  have hx : D-t*c ≤ r := by linarith [(div_le_iff₀ ht).mp hc]
  have hy := (div_pos (sub_pos.mpr hr) ht).le.trans hc
  rw [hB.formula hr hs hy, hF.formula hr ht hy, max_eq_left hx, ← max_sub_sub_right,
    sub_self, sub_right_comm]

/-- The maximum is attained at the first corner and at no other order. -/
theorem unique_maximum (hB : Corner B D r s) (hF : Corner F D r t)
    (hr : r < D) (hs : 0 < s) (hst : s < t) :
    let v := (D-r)/t
    B v - F v = (t-s)*v ∧ ∀ c, 0 ≤ c → c ≠ v → B c - F c < B v - F v := by
  let v := (D-r)/t
  have ht := hs.trans hst
  have hv : 0 < v := div_pos (sub_pos.mpr hr) ht
  have hp := before_turn hB hF hr hs hst hv.le le_rfl
  refine ⟨hp, ?_⟩
  intro c hc hcv
  rw [hp]
  rcases lt_or_gt_of_ne hcv with h|h
  · rw [before_turn hB hF hr hs hst hc h.le]
    exact mul_lt_mul_of_pos_left h (sub_pos.mpr hst)
  · rw [after_turn hB hF hr hs hst h.le]
    have hvt : v * t = D-r := div_mul_cancel₀ _ ht.ne'
    refine max_lt (mul_pos (sub_pos.mpr hst) hv) ?_
    linarith only [hvt, mul_lt_mul_of_pos_left h hs]

theorem strict_interval (hB : Corner B D r s) (hF : Corner F D r t)
    (hr : r < D) (hs : 0 < s) (hst : s < t)
    {c : ℝ} (hc : 0 < c) :
    F c < B c ↔ c < (D-r)/s := by
  rw [← sub_pos, lt_div_iff₀ hs]
  rcases le_total c ((D-r)/t) with h|h
  · rw [before_turn hB hF hr hs hst hc.le h]
    have ht := (le_div_iff₀ (hs.trans hst)).mp h
    exact iff_of_true (mul_pos (sub_pos.mpr hst) hc)
      ((mul_lt_mul_of_pos_left hst hc).trans_le ht)
  · rw [after_turn hB hF hr hs hst h, lt_max_iff, lt_self_iff_false, false_or,
      sub_pos, mul_comm]

end ExactProfiles
