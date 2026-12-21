import PlanarPins.Shift

/-! At the first post-crossing test, the window is genuine and no debt loss has occurred. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t u v a : ℝ} {f X : ℝ → ℝ}
namespace Steps

variable (S : Steps t f X)
include S

theorem past (c : Crossing f X u) (H : First (ramped f u) v) : 1+u ≤ 2*v := by
  by_contra! ht
  have hv := H.band.2
  have hw := H.minimum (2*v-1) ⟨le_rfl,by linarith only [hv]⟩
  rw [left_ramp f (by linarith only [ht] : 2*v-1 ≤ u)] at hw
  rcases le_total v u with h|h
  · rw [left_ramp f h] at hw
    linarith only [hw,ht,c.point.2]
  · rw [right_ramp f h] at hw
    linarith only [S.left_min c h hv ht.le,ht,hw]

theorem debt_floor (c : Crossing f X u) (H : First (ramped f u) v) :
    ∀ y ∈ Icc u v, debt f 1 u ≤ debt f 1 y := by
  have hv := H.band.2
  have he := S.past c H
  have hu : u ≤ v := by linarith only [hv,he]
  have hr (b) (hb : b ∈ Ico u v) : debt f 1 u ≤ debt f 1 b := by
    have hb' := hb.2.le.trans hv
    obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb.1)
      ((S.pin.debt_cont 1).mono (Icc_subset_Icc c.point.1 hb'))
    rcases hz.1.eq_or_lt with h|h
    · rw [h]
      exact hm ⟨hb.1,le_rfl⟩
    rcases le_total (2*z) (1+u) with hs|hs
    · exact (S.no_new_low c h (hz.2.trans hb') hs
        (fun _ hx => hm ⟨hx.1,hx.2.trans hz.2⟩)).elim
    have ht : z ∈ tests (ramped f u) (ramped f u) := by
      refine ⟨⟨by linarith only [hs,c.point.1],hz.2.trans hb'⟩,?_⟩
      intro x hx
      have hx' : u ≤ x := by linarith only [hs,hx.1]
      rw [right_ramp f h.le,right_ramp f hx']
      exact hm ⟨hx',hx.2.trans hz.2⟩
    exact ((hz.2.trans_lt hb.2).not_ge (H.2 ht)).elim
  intro y hy
  rcases hy.2.eq_or_lt with h|h
  · subst y
    rcases hu.eq_or_lt with e|e
    · rw [e]
    have hx := close_right e (p:=fun x => x ∈ Icc u v ∧ debt f 1 u ≤ debt f 1 x)
      (isClosed_Icc.isClosed_le continuousOn_const
        ((S.pin.debt_cont 1).mono (Icc_subset_Icc c.point.1 hv)))
      (fun x hx => ⟨⟨hx.1,hx.2.le⟩,hr x hx⟩)
    exact hx.2
  · exact hr y ⟨hy.1,h⟩

theorem shift_gain (c : Crossing f X u) (H : First (ramped f u) v)
    (ha : u ≤ a) (hav : a ≤ v)
    (hm : ∀ y ∈ Icc a v, debt f 1 a ≤ debt f 1 y) :
    credit X a + (v-a) ≤ credit X v := by
  have hk : ∀ y ∈ Icc a v, ramped f u a ≤ ramped f u y := by
    intro y hy
    rw [right_ramp f ha,right_ramp f (ha.trans hy.1)]
    exact hm y hy
  have hh := ramp_cont S.pin c.point
  -- In the propagation only subintervals of [a,v] matter.
  let R (x : ℝ) := credit X a + (x-a) ≤ credit X x
  have hR : R a := by simp [R]
  have hs {x y} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ v) (hr : 2*y ≤ 1+x)
      (hw : ∀ z ∈ Icc x y, ramped f u x ≤ ramped f u z) (h : R x) : R y := by
    rcases hxy.eq_or_lt with rfl|hxy
    · exact h
    have hf : ∀ z ∈ Icc x y, debt f 1 x ≤ debt f 1 z := by
      intro z hz
      have h₁ := hw z hz
      rwa [right_ramp f (ha.trans hx),right_ramp f (ha.trans (hx.trans hz.1))] at h₁
    have hx' := c.point.1.trans (ha.trans hx)
    have hy' := hy.trans H.band.2
    have he := S.step hx' hxy hy' hr
    rw [L_debt S.pin hx' hxy.le hy' hf] at he
    unfold R at h ⊢
    linarith only [h,he]
  rcases hav.eq_or_lt with h|h
  · simp [h]
  apply close_right h (p:=fun x => credit X a + (x-a) ≤ credit X v)
    (isClosed_le (continuous_const.add (continuous_id.sub continuous_const)) continuous_const)
  intro x hx
  have ht := propagate hh H (c.point.1.trans ha) hk R hR hs hx.1 hx.2
  exact ht.trans (S.mono ⟨(c.point.1.trans ha).trans hx.1,hx.2.le.trans H.band.2⟩
    (band_sub H.band) hx.2.le)

end Steps

end PlanarPins
