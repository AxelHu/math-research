import PlanarPins.Contact

/-! Recover the entire conditional profile and the three pieces of the pin bound. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t v a : ℝ} {f X : ℝ → ℝ}
namespace Steps

variable (S : Steps t f X)
include S

theorem pin_bound (H : First (debt f 1) v)
    (ha : a ∈ Icc 0 (2*v-1)) (hm : ∀ y ∈ Icc a v, debt f 1 a ≤ debt f 1 y)
    (hs : a = bend t) (hf : f a = 2*a) (hv : f v = t)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : pinFloor t y ≤ f y := by
  have h₁ := band_sub H.band
  have h₂ : a ≤ 1 := by linarith only [ha.2,h₁.2]
  rcases le_total y a with h|h
  · exact (min_le_left _ _).trans (by linarith only [S.pin.slope hy.1 h h₂,hf])
  apply le_trans (min_le_right _ _)
  rcases le_total y v with h'|h'
  · have ht := hm y ⟨h,h'⟩
    unfold debt at ht
    exact (min_le_left _ _).trans (by linarith only [ht,hs,hf])
  · exact (min_le_right _ _).trans (hv.symm.le.trans (S.pin.mono h₁ hy h'))

theorem spatial_shape (H : First (debt f 1) v) (hv : v = stop t) (hx : X 1 = rho t) (hc : credit X v = v)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : X y = spatial t y := by
  have hv' := band_sub H.band
  have hs : 1-v = rho t := by rw [hv]; unfold stop rho; ring
  rcases le_total y (rho t) with h|h
  · rw [spatial,min_eq_left h]
    have he := S.mono hv' (reflect hy) (by linarith only [h,hs])
    have he' := S.mono (reflect hy) ⟨zero_le_one,le_rfl⟩ (reflect hy).2
    rw [S.credit_one] at he'
    unfold credit at he he' hc
    rw [sub_sub_cancel] at he he'
    linarith only [he,he',hc,hs,hx]
  · rw [spatial,min_eq_right h]
    have he := S.space.mono (reflect hv') hy (by linarith only [h,hs])
    have he' := S.space.mono hy ⟨zero_le_one,le_rfl⟩ hy.2
    unfold credit at hc
    linarith only [he,he',hc,hx]

theorem rigid (hx : rho t ≤ X 1) :
    f 1 = t ∧ X 1 = rho t ∧ (∀ v, First (debt f 1) v → v = stop t) ∧
      f (bend t) = 2*bend t ∧ f (stop t) = t ∧
      ∀ y ∈ Icc (0:ℝ) 1, pinFloor t y ≤ f y ∧ X y = spatial t y := by
  obtain ⟨v,a,W,H,hv,hs,hf,hx',ht,hg⟩ := S.pinned hx
  have hc := W.full
  rw [credit_zero,zero_add,sub_zero] at hc
  refine ⟨hf,hx',fun y hy => (IsLeast.unique hy H).trans hv,hs ▸ hg,hv ▸ ht,?_⟩
  exact fun _ hy => ⟨S.pin_bound H ⟨W.before,W.room⟩ W.least hs hg ht hy,
    S.spatial_shape H hv hx' hc hy⟩

end Steps

end PlanarPins
