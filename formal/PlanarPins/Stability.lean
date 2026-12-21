import PlanarPins.Balance

/-! Locate the two contact points and the final crossing with explicit error budgets. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


variable {t e u v a : ℝ} {f X : ℝ → ℝ}

/-- The defect splits into a crossing penalty and a geometric slack.
No division by the distance from the endpoint is made here. -/
structure Bounds (t e : ℝ) (f X : ℝ → ℝ) (u v a : ℝ) : Prop where
  witness : Witness f X u v a
  early : bend t*u ≤ 2*e
  slack : 2*v-1-a ≤ 4*e
  final : f 1 ≤ t+3*e
  left : stop t-3*e ≤ v
  right : v ≤ stop t+e+u
  firstA : bend t-10*e ≤ a
  lastA : a ≤ bend t+2*e+2*u
  terminal : t-9*e-2*u ≤ f v
  anchor : 2*bend t-20*e-3*u ≤ f a
  top : X 1 ≤ rho t+3*e+u

theorem Steps.bounds (S : Steps (t-e) f X) (hn : 0 ≤ e) (he : 2*e ≤ bend t)
    (hx : rho t-e ≤ X 1) (W : Witness f X u v a) : Bounds t e f X u v a := by
  have hu := W.crossing.point
  have hv := band_sub W.first.band
  have ht : 2*bend t ≤ 2*(t-e)-1 := by
    unfold bend stop at he ⊢
    linarith only [he]
  have hr : 2*bend t*u ≤ 2*f u-u := by
    linarith only [mul_le_mul_of_nonneg_right ht hu.1,S.pin.floor u hu]
  have hw : 0 ≤ bend t*u := by
    exact mul_nonneg (by linarith only [hn,he]) hu.1
  have hf : 0 ≤ f u := S.pin.zero.ge.trans (S.pin.mono ⟨le_rfl,zero_le_one⟩ hu hu.1)
  have h₁ := S.pin.floor 1 ⟨zero_le_one,le_rfl⟩
  have h₂ : credit X 1 ≤ stop t+e := by
    unfold rho at hx
    unfold stop
    linarith only [hx,S.credit_one]
  have hh : f 1+2*bend t*u+(2*v-1-a) ≤ t+3*e := by
    unfold stop at h₂
    linarith only [S.balance W,h₂,hr]
  have hg : v-u ≤ credit X v := by linarith only [W.full,hf,W.crossing.value]
  have hh' := S.mono hv ⟨zero_le_one,le_rfl⟩ hv.2
  have hl : stop t-3*e ≤ v := by
    unfold stop at h₂ ⊢
    linarith only [W.tail,W.room,h₁,h₂,hf]
  have hk : v ≤ stop t+e+u := by linarith only [hg,hh',h₂]
  have hd : 2*v-1-a ≤ 4*e := by linarith only [hh,h₁,hw]
  have ha : bend t-10*e ≤ a := by unfold bend; linarith only [hd,hl]
  have hv' : t-9*e-2*u ≤ f v := by linarith only [hl,hg,h₂,h₁,W.last]
  refine ⟨W,by linarith only [hh,W.room,h₁],hd,by linarith only [hh,W.room,hw],
    hl,hk,ha,by unfold bend; linarith only [hk,W.room],hv',?_,?_⟩
  · have hc := W.contact
    unfold debt at hc
    unfold bend stop at ha ⊢
    unfold stop at hk
    linarith only [hc,hv',ha,hk]
  · unfold rho
    unfold stop at hl
    linarith only [hl,hg,hh',S.credit_one]

end PlanarPins
