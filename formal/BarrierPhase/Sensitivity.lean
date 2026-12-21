import BarrierPhase.WidthFlow

/-! Comparison of log sensitivity with the relative separation of three widths.
The linear error in b integrates to a bounded cost along increasing b. -/

noncomputable section

namespace BarrierPhase.WidthFlow

open Real Filter Topology Set

theorem ratio_slack {c s r b : ℝ} (hc : 0 < c) (hcs : c ≤ s)
    (hsr : s ≤ r) (hr : r ≤ 1) (hb : r - s ≤ b) :
    1 + c / 4 - 10 / c^2 * b ≤ ratio s r := by
  have hs := hc.trans_le hcs
  have hr0 := hs.trans_le hsr
  have hs1 := hsr.trans hr
  have hb0 := (sub_nonneg.mpr hsr).trans hb
  let f := fun t : ℝ ↦ t * (t + (1 + t) * s)
  have hf : c^2 ≤ f r := by
    dsimp [f]
    nlinarith [hcs.trans hsr, mul_nonneg hr0.le (mul_nonneg
      (show 0 ≤ 1 + r by positivity) hs.le)]
  have hdiff : f r - f s ≤ 5 * b := by
    have hlin : (r + s) * (1 + s) + s ≤ 5 := by
      nlinarith [mul_le_mul_of_nonneg_right hr hs.le]
    dsimp [f]
    linarith only [hb, mul_le_mul_of_nonneg_left hlin (sub_nonneg.mpr hsr)]
  have hadd : (1 + c / 4) * (f r - f s) ≤ 10 * b := by
    apply (mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 1 + c / 4 by positivity)).trans
    nlinarith [mul_le_mul_of_nonneg_right (hcs.trans hs1) hb0]
  have hdiag : (1 + c / 4) * f s ≤ 2 * (1 + r + r^2) * s^2 := by
    calc
      _ ≤ (1 + s / 4) * f s := mul_le_mul_of_nonneg_right (by linarith)
        (show 0 ≤ f s by dsimp [f]; positivity)
      _ ≤ 2 * (1 + s + s^2) * s^2 := by
        dsimp [f]
        linarith [show 0 ≤ s^3 by positivity, show 0 ≤ s^4 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hcost : 10 * b ≤ 10 / c^2 * b * f r := by
    calc
      _ = 10 / c^2 * b * c^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  change _ ≤ 2 * (1 + r + r^2) * s^2 / f r
  rw [le_div_iff₀ ((sq_pos_of_pos hc).trans_le hf)]
  linarith only [hadd, hdiag, hcost]

private theorem increasing_limit {t x : ℝ} {g : ℝ → ℝ}
    (hl : Tendsto g atTop (𝓝 x))
    (hd : ∀ u ∈ Ici t, ∃ d : ℝ, HasDerivAt g d u ∧ 0 ≤ d) :
    g t ≤ x := by
  have hdiff : DifferentiableOn ℝ g (Ici t) := fun u hu ↦ by
    obtain ⟨_, h, _⟩ := hd u hu
    exact h.differentiableAt.differentiableWithinAt
  have hmon : MonotoneOn g (Ici t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t) hdiff.continuousOn
      (hdiff.mono interior_subset) ?_
    intro u hu
    obtain ⟨_, h, h'⟩ := hd u (interior_subset hu)
    rwa [h.deriv]
  refine ge_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  exact hmon (self_mem_Ici) (mem_Ici.mpr hu) hu

theorem sensitivity_growth {t c a : ℝ} {b h : ℝ → ℝ}
    (hc : 0 < c) (hstart : h t = 0)
    (hend : Tendsto h atTop (𝓝 a)) (bend : Tendsto b atTop (𝓝 1))
    (flow : ∀ u ∈ Ici t, 0 < b u ∧ ∃ s r d : ℝ, c ≤ s ∧ s ≤ r ∧ r ≤ 1 ∧
      r - s ≤ b u ∧ 0 ≤ d ∧ HasDerivAt b (d * b u) u ∧
      HasDerivAt h (ratio s r * d) u) :
    (1 + c / 4) * (-log (b t)) - 10 / c^2 ≤ a ∧
      a ≤ 2 * (-log (b t)) := by
  have ht := (flow t self_mem_Ici).1
  have hb := bend.log one_ne_zero
  rw [log_one] at hb
  constructor
  · have he := (hend.sub (hb.const_mul (1 + c / 4))).add (bend.const_mul (10 / c^2))
    have hi := increasing_limit (t := t) he (by
      intro u hu
      obtain ⟨hp, s, r, d, hs, hr, hr', hrb, hd, db, dh⟩ := flow u hu
      have dl := db.log hp.ne'
      rw [mul_div_cancel_right₀ _ hp.ne'] at dl
      refine ⟨_, (dh.sub (dl.const_mul (1 + c / 4))).add (db.const_mul (10 / c^2)), ?_⟩
      linarith only [mul_le_mul_of_nonneg_right (ratio_slack hc hs hr hr' hrb) hd])
    simp only [hstart, sub_zero, mul_zero, mul_one] at hi
    linarith only [hi, show 0 ≤ 10 / c^2 * b t by positivity]
  · have hi := increasing_limit (t := t) ((hb.const_mul 2).sub hend) (by
      intro u hu
      obtain ⟨hp, s, r, d, hs, hr, hr', _, hd, db, dh⟩ := flow u hu
      have dl := db.log hp.ne'
      rw [mul_div_cancel_right₀ _ hp.ne'] at dl
      refine ⟨_, (dl.const_mul 2).sub dh, ?_⟩
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
        (ratio_upper (hc.trans_le hs) hr hr') hd))
    simp only [hstart, sub_zero, mul_zero] at hi
    linarith

end BarrierPhase.WidthFlow
