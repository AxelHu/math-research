import LocalPollard.PeriodicScoreTail

/-! The short period, the exact average of its least-favorable window,
and finite-scale upper bounds through the transition to saturation. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

def shortPeriod (θ h : ℝ) : ℝ := h/(1+θ*h)

def window (θ h a : ℝ) : ℝ := (a+max (a+θ*h-1) 0)/(1+θ*h)

def exactRatio (θ h p q a : ℝ) : ℝ := layerGap θ h p q a a/h

def shortRatio (θ h p q a : ℝ) : ℝ :=
  layerGap θ (shortPeriod θ h) p q a (window θ h a)/h

variable {θ h p q a : ℝ}

theorem shortPeriod_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Icc (0 : ℝ) 1) :
    shortPeriod θ h ∈ Icc (0 : ℝ) 1 ∧ shortPeriod θ h ≤ h ∧ h-shortPeriod θ h ≤ h^2 := by
  have hθh := mul_nonneg hθ.1 hh.1
  have hd : 0 < 1+θ*h := by linarith only [hθh]
  have hr : 0 ≤ shortPeriod θ h := div_nonneg hh.1 hd.le
  have he : shortPeriod θ h * (1+θ*h) = h := div_mul_cancel₀ _ hd.ne'
  have hu : shortPeriod θ h ≤ h := by linarith only [he,mul_nonneg hr hθh]
  have hv := mul_le_mul hu (mul_le_of_le_one_left hh.1 hθ.2) hθh hh.1
  exact ⟨⟨hr,hu.trans hh.2⟩,hu,by linarith only [he,hv]⟩

theorem window_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) : window θ h a ∈ Icc (0 : ℝ) a := by
  have ht := mul_nonneg hθ.1 hh.1
  have hd : 0 < 1+θ*h := by linarith only [ht]
  have hu := (mul_le_of_le_one_left hh.1 hθ.2).trans hh.2
  have h₁ := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hu)
  have hc : max (a+θ*h-1) 0 ≤ a*(θ*h) :=
    max_le (by linarith only [h₁]) (mul_nonneg ha.1 ht)
  exact ⟨div_nonneg (add_nonneg ha.1 (le_max_right _ _)) hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [hc])⟩

theorem window_unsaturated (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hu : a+θ*h ≤ 1) :
    window θ h a = a*(1-θ*shortPeriod θ h) := by
  have hd : 0 < 1+θ*h := by positivity
  have he : shortPeriod θ h * (1+θ*h) = h := div_mul_cancel₀ _ hd.ne'
  rw [window,max_eq_right (sub_nonpos.mpr hu),add_zero]
  apply (div_eq_iff hd.ne').mpr
  linarith only [congrArg (fun u : ℝ => a*θ*u) he]

theorem exactRatio_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    exactRatio θ h p q a ≤ periodValue θ + 5*h/4 := by
  apply (div_le_iff₀ hh.1).mpr
  have he := exact_upper hθ ⟨hh.1.le,hh.2⟩ hp hq ha
  linarith only [he,mul_le_mul_of_nonneg_left (leading_le hθ hp hq ha) hh.1.le]

theorem shortValue_nn (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 ≤ shortValue θ := by
  have he := shortScore_le hθ (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have hz : shortScore θ 0 = 0 := by
    unfold shortScore
    dsimp only
    simp only [mul_zero,sub_zero,add_zero]
    rw [max_eq_right (by linarith only [hθ.1] : -θ-1/2 ≤ 0)]
    norm_num
  rwa [hz] at he

theorem shortRatio_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    shortRatio θ h p q a ≤ shortValue θ + 7*h/4 := by
  have hh' : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le,hh.2⟩
  obtain ⟨hr,hu,_⟩ := shortPeriod_bounds hθ hh'
  have hs := pow_le_pow_left₀ hr.1 hu 2
  unfold shortRatio
  apply (div_le_iff₀ hh.1).mpr
  rcases le_total (a+θ*h) 1 with ht|ht
  · rw [window_unsaturated hθ.1 hh.1.le ht]
    have he := (unsaturated_error hθ hr hp hq ha).2
    have hv := mul_le_mul_of_nonneg_left (shortLeading_le hθ hp hq ha) hr.1
    have hw := mul_le_mul_of_nonneg_right hu (shortValue_nn hθ)
    linarith only [he,hv,hw,hs]
  have hb := window_le hθ hh' ha
  have hx := (foldedMass_bounds hθ hr hp).1
  have hy := (foldedMass_bounds hθ hr hq).1
  have hc := arcCost_mono hb.1 hb.2 hx hy
  rw [← arcCost_turn _ _ (window θ h a), ← arcCost_turn _ _ a] at hc
  have hf := exact_upper hθ hr hp hq ha
  have hv : leading θ p q a ≤ h/2 := by
    linarith only [leading_tail hθ hp hq ha,ht,mul_le_of_le_one_left hh.1.le hθ.2]
  have hw := mul_le_mul_of_nonneg_left hv hr.1
  have hn := mul_nonneg (shortValue_nn hθ) hh.1.le
  unfold layerGap at hf ⊢
  linarith only [hc,hf,hs,hw,mul_le_mul_of_nonneg_right hu hh.1.le,hn]

end LocalPollard.PeriodicScore
