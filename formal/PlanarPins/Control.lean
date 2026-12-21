import PlanarPins.Stability

/-! Uniform pin and spatial control before eliminating the crossing coordinate. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t e u v a y : ℝ} {f X : ℝ → ℝ}

namespace Bounds

variable (H : Bounds t e f X u v a) (S : Steps (t-e) f X)

include H S

/-- Keeping the correlation between v and f(v) removes the loss from
using the separate lower and upper estimates for the anchor a. -/
theorem value (hx : rho t-e ≤ X 1) : t-2*stop t-3*e+2*v-u ≤ f v := by
  have hu := H.witness.crossing.point
  have hh := mul_le_mul_of_nonneg_right S.floor.le hu.1
  have hn : u ≤ 2*credit X u := by
    linarith only [S.pin.floor u hu,hh,H.witness.crossing.value]
  unfold rho at hx
  unfold stop
  linarith only [hn,H.witness.last,H.witness.full,S.credit_one,hx,
    S.pin.floor 1 ⟨zero_le_one,le_rfl⟩]

theorem pin (he : 0 ≤ e) (hx : rho t-e ≤ X 1) (hy : y ∈ Icc (0:ℝ) 1) :
    pinFloor t y-(9*e+2*u) ≤ f y := by
  have hv := band_sub H.witness.first.band
  have hu := H.witness.crossing.point.1
  have hh := H.value S hx
  have hl := H.left
  have hr := H.right
  have hc := H.witness.contact
  unfold stop at hh hl hr
  unfold debt at hc
  rcases le_total y a with ha|ha
  · have ha' : a ≤ 1 := by linarith only [H.witness.room,hv.2]
    have hl' : pinFloor t y ≤ 2*y := min_le_left _ _
    linarith only [hl',he,hu,hr,hh,hc,H.witness.room,S.pin.slope hy.1 ha ha']
  have hm : pinFloor t y ≤ min (y+bend t) t := min_le_right _ _
  rcases le_total y v with hy'|hy'
  · have hw := H.witness.least y ⟨ha,hy'⟩
    have hf := hm.trans (min_le_left _ _)
    unfold debt at hw
    unfold bend stop at hf
    linarith only [he,hu,hl,hh,hc,hw,hf]
  · linarith only [hm.trans (min_le_right _ _),H.terminal,S.pin.mono hv hy hy']

theorem space (he : 0 ≤ e) (hx : rho t-e ≤ X 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |X y-spatial t y| ≤ 4*e+u := by
  have hv := band_sub H.witness.first.band
  have hu := H.witness.crossing.point
  have hh := S.mono ⟨le_rfl,zero_le_one⟩ hu hu.1
  rw [credit_zero] at hh
  have hc : v-u ≤ credit X v := by linarith only [H.witness.full,hh]
  have h₁ : spatial t y ≤ y := min_le_left _ _
  have h₂ : spatial t y ≤ rho t := min_le_right _ _
  apply abs_le.mpr
  constructor
  · rcases le_total (1-v) y with h|h
    · have hw := S.space.mono (reflect hv) hy h
      unfold credit at hc
      linarith only [he,hx,hc,hw,h₂]
    · have hw := S.mono hv (reflect hy) (by linarith only [h])
      have hl := H.left
      unfold stop at hl
      unfold credit at hw hc
      rw [sub_sub_cancel] at hw
      unfold rho at hx
      linarith only [h₁,hw,hc,hx,hl]
  · have hw := S.mono (reflect hy) ⟨zero_le_one,le_rfl⟩ (reflect hy).2
    rw [S.credit_one] at hw
    unfold credit at hw
    rw [sub_sub_cancel] at hw
    rcases le_total y (rho t) with hk|hk
    · rw [spatial,min_eq_left hk]
      linarith only [hw,hu.1,he]
    · rw [spatial,min_eq_right hk]
      linarith only [S.space.mono hy ⟨zero_le_one,le_rfl⟩ hy.2,H.top,he]

end Bounds

end PlanarPins
