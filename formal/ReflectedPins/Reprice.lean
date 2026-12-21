import ReflectedPins.LiftColumns

/-! A real cost parameter with equal slack reuses the unchanged long-gap and terminal estimates. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n b v d k : ℕ} {p q E C D r s t : ℝ} (R : Rows n p q E)

def reprice (p q C D r : ℝ) := r-(p-q)*(C-D)/rate p q

theorem same_slack (g : Gain p q D r) (C : ℝ) :
    slack p q C (reprice p q C D r) = slack p q D r := by
  have hw := g.pos.ne'
  unfold reprice slack
  field_simp
  ring

include R in
theorem price_le (g : Gain p q D r) (hc : D ≤ C) : reprice p q C D r ≤ r :=
  sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr R.qle)
    (sub_nonneg.mpr hc)) g.pos.le)

include R in
theorem new_gain (g : Gain p q D r) (hc : D ≤ C) :
    Gain p q C (reprice p q C D r) :=
  ⟨g.pos,g.charge.trans hc,(same_slack g C).symm ▸ g.openGap,
    by linarith only [R.price_le g hc,g.spare]⟩

include R in
theorem new_cost (g : Gain p q D r) (hc : D ≤ C) :
    liftCost n p q E C D r ≤ blockCost n p q E C (reprice p q C D r) := by
  have hh : flatCost p q D r ≤ flatCost p q C (reprice p q C D r) := by
    unfold flatCost
    have hw : 0 ≤ 2*(p-q)+2 := by linarith only [R.qle]
    linarith only [R.price_le g hc,mul_le_mul_of_nonneg_right hc hw]
  have hw : weightCost p q D r ≤ weightCost p q C (reprice p q C D r) := by
    unfold weightCost
    rw [same_slack g C]
    exact div_le_div_of_nonneg_right (by linarith only [hh,hc]) g.openGap.le
  unfold liftCost blockCost floorCost
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hw le_rfl) (g.charge.trans hc))
    (sqrt_nonneg _)) le_rfl

theorem lift_peak (g : Gain p q D r) (hc : D ≤ C) (slope : R.Slope C D)
    (hgap : R.Gap C r) (peak : R.Peak C b) :
    R.loss C b ≤ chargeCost n p q E C (reprice p q C D r) := by
  have hm := R.new_cost g hc
  have hn := R.new_gain g hc
  rcases R.lift_split slope g.charge g.pos.le peak with h|⟨v,hv,hvb,hbv,h,hw⟩
  · have hh := R.lift_block hn.charge g hgap peak.1 le_rfl h
      (Nat.zero_le b) (by omega) (.inl rfl)
    exact R.cross hn peak (hh.trans (add_le_add le_rfl hm)) (by intro w _ he;omega)
  · have h₁ : shift b v ≤ b := by unfold shift;omega
    have h₂ : b-shift b v ≤ v := by unfold shift;omega
    have hh := R.lift_block hn.charge g hgap peak.1 h₁ h hvb h₂ (.inr ⟨v,hv,hvb,rfl⟩)
    exact R.cross hn peak (hh.trans (add_le_add le_rfl hm)) hw

theorem lift_charge (g : Gain p q D r) (hc : D ≤ C) (slope : R.Slope C D)
    (hgap : R.Gap C r) (hu : v ∈ R.S) :
    C*R.M v ≤ R.z v+chargeCost n p q E C (reprice p q C D r) := by
  obtain ⟨j,hj,h⟩ := exists_max_image R.S (R.loss C) ⟨v,hu⟩
  have hk := (h v hu).trans (R.lift_peak g hc slope hgap (b:=j) ⟨hj,h⟩)
  unfold loss at hk
  linarith only [hk]

end Rows

end ReflectedPins
