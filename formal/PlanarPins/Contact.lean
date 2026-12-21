import PlanarPins.Balance

/-! The exact endpoint forces the last credit crossing to be the origin. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t v : ℝ} {f X : ℝ → ℝ}

theorem first_at_zero (H : First (ramped f 0) v) : First (debt f 1) v := by
  have eq : tests (ramped f 0) (ramped f 0) = tests (debt f 1) (debt f 1) := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun y hy => ?_⟩
      simpa only [right_ramp f (band_sub hx).1,right_ramp f (window_sub hx hy).1] using h y hy
    · rintro ⟨hx,h⟩
      refine ⟨hx,fun y hy => ?_⟩
      rw [right_ramp f (band_sub hx).1,right_ramp f (window_sub hx hy).1]
      exact h y hy
  unfold First at H ⊢
  rwa [eq] at H

theorem Steps.pinned (S : Steps t f X) (hx : rho t ≤ X 1) :
    ∃ v a, Witness f X 0 v a ∧ First (debt f 1) v ∧
      v = stop t ∧ a = bend t ∧ f 1 = t ∧ X 1 = rho t ∧ f v = t ∧ f a = 2*a := by
  obtain ⟨u,v,a,H⟩ := S.witness
  have hu := S.crossing_zero hx H.crossing
  subst u
  have h := first_at_zero H.first
  have hv := band_sub h.band
  have hz := H.full
  rw [credit_zero,zero_add,sub_zero] at hz
  have hc := S.mono hv ⟨zero_le_one,le_rfl⟩ hv.2
  have ht := S.pin.floor 1 ⟨zero_le_one,le_rfl⟩
  have h₁ := S.credit_one
  have h₂ := H.tail
  rw [S.pin.zero] at h₂
  unfold rho at hx
  have hk : v = stop t := by unfold stop; linarith only [hz,hc,H.room,h₂,ht,hx,h₁]
  have hj : a = bend t := by unfold bend; rw [←hk]; linarith only [hz,hc,H.room,h₂,ht,hx,h₁]
  have hf : f 1 = t := by linarith only [hz,hc,H.room,h₂,ht,hx,h₁]
  have hg : X 1 = rho t := by unfold rho; linarith only [hz,hc,H.room,h₂,ht,hx,h₁]
  have hw : f v = t := by
    linarith only [hz,hc,H.room,h₂,ht,hx,h₁,H.last,hf,S.pin.mono hv ⟨zero_le_one,le_rfl⟩ hv.2]
  refine ⟨v,a,H,h,hk,hj,hf,hg,hw,?_⟩
  have he := H.contact
  unfold debt at he
  unfold bend stop at hj
  unfold stop at hk
  linarith only [he,hk,hj,hw]

end PlanarPins
