import PlanarPins.Recenter

/-! The two credit inequalities and the exact nonnegative remainder at the crossing. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t u v a : ℝ} {f X : ℝ → ℝ}

/-- a is the final contact on or before the left endpoint of the
post-crossing window. Only the lower test and the contact are needed. -/
structure Witness (f X : ℝ → ℝ) (u v a : ℝ) : Prop where
  crossing : Crossing f X u
  first : First (ramped f u) v
  before : u ≤ a
  room : a ≤ 2*v-1
  contact : debt f 1 a = debt f 1 v
  least : ∀ y ∈ Icc a v, debt f 1 a ≤ debt f 1 y
  full : credit X v = credit X u + (v-u)
  tail : f 1 + f u + v-a ≤ 2*credit X 1
  last : f 1-f v ≤ 2*(credit X 1-credit X v)

namespace Steps

variable (S : Steps t f X)
include S

theorem locate (c : Crossing f X u) (H : First (ramped f u) v) :
    ∃ a, Witness f X u v a := by
  have hp := S.past c H
  have hv := band_sub H.band
  have hu : u ≤ v := by linarith only [hp,hv.2]
  have hd := S.debt_floor c H
  have hh := hd v ⟨hu,le_rfl⟩
  have h₀ : ramped f u 0 ≤ ramped f u v := by
    rw [left_ramp f c.point.1,right_ramp f hu]
    linarith only [hh,c.point.1]
  obtain ⟨a,ha,he,hm⟩ := last_contact (ramp_cont S.pin c.point) H h₀
  have ha' : u ≤ a := by
    by_contra! hl
    rw [left_ramp f hl.le,right_ramp f hu] at he
    linarith only [hh,hl,he]
  have hav : a ≤ v := by linarith only [ha.2,hv.2]
  rw [right_ramp f ha',right_ramp f hu] at he
  have hw : ∀ y ∈ Icc a v, debt f 1 a ≤ debt f 1 y := by
    intro y hy
    have hx := hm y hy
    rwa [right_ramp f ha',right_ramp f (ha'.trans hy.1)] at hx
  have hg := S.shift_gain c H le_rfl hu hd
  have hG : credit X v = credit X u + (v-u) := by
    have hx := S.space.mono (reflect hv) (reflect c.point) (sub_le_sub_left hu 1)
    unfold credit at hg ⊢
    linarith only [hg,hx]
  have h₁ := S.shift_gain c H ha' hav hw
  have h₂ := S.half_gain c.point.1 ha' (hav.trans hv.2)
  have h₃ := S.half_gain hv.1 hv.2 le_rfl
  refine ⟨a,c,H,ha',ha.2,he,hw,hG,?_,by linarith only [h₃]⟩
  unfold debt at he
  linarith only [h₁,h₂,h₃,he,c.value]

theorem witness : ∃ u v a, Witness f X u v a := by
  obtain ⟨u,c⟩ := S.crossing
  obtain ⟨v,H⟩ := first_hit (ramp_cont S.pin c.point)
  exact ⟨u,v,S.locate c H⟩

theorem balance (H : Witness f X u v a) :
    1+f 1+2*f u-u+(2*v-1-a) ≤ 3*credit X 1 := by
  have hv := band_sub H.first.band
  linarith only [S.mono hv ⟨zero_le_one,le_rfl⟩ hv.2,
    H.full,H.tail,H.crossing.value]

theorem crossing_zero (hx : rho t ≤ X 1) {u : ℝ} (c : Crossing f X u) : u = 0 := by
  obtain ⟨v,H⟩ := first_hit (ramp_cont S.pin c.point)
  obtain ⟨a,W⟩ := S.locate c H
  by_contra hu
  have hh := mul_lt_mul_of_pos_right S.floor (lt_of_le_of_ne c.point.1 (Ne.symm hu))
  unfold rho at hx
  linarith only [S.balance W,S.credit_one,S.pin.floor u c.point,S.pin.floor 1
    ⟨zero_le_one,le_rfl⟩,hh,hx,W.room]

end Steps

end PlanarPins
