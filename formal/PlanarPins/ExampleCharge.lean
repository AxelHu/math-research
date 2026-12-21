import PlanarPins.ExampleProfiles

/-! Single-interval costs at the crossing and on either side of the stopping time. -/

noncomputable section
open Set Filter SharpProfiles
open scoped Classical

namespace PlanarPins


namespace Example
namespace Range

variable {t u a b : ℝ} (R : Range t u)
include R

theorem pin_left (ha : a ≤ u) : pin t u a = t*a := by
  unfold pin
  rw [ramp_left (by linarith only [R.upper] : t ≤ 2) ha,min_eq_right]
  linarith only [mul_le_mul_of_nonneg_left (ha.trans R.end_le) R.nonneg]

theorem pay_left (ha : a ≤ u) : pay t u a = t*a := by
  unfold pay
  rw [ramp_left R.upper ha,min_eq_right]
  exact (mul_le_mul_of_nonneg_left ha R.nonneg).trans R.cap_ge

theorem pay_middle (h : u ≤ a) (ha : a ≤ endTime t u) :
    pay t u a = t*u+(a-u) := by
  unfold pay
  rw [ramp_right R.upper h,one_mul,min_eq_right]
  unfold endTime at ha
  linarith only [ha]

theorem pay_late (h : endTime t u ≤ a) : pay t u a = endPay t u := by
  unfold pay
  rw [ramp_right R.upper (R.time_bounds.1.trans h),one_mul,min_eq_left]
  unfold endTime at h
  linarith only [h]

theorem start_window : u ≤ 2*endTime t u-1 := by
  have hw : 0 ≤ bend t := by unfold bend stop; linarith only [R.above]
  have hh : 2*endTime t u-1 = u+(1-u)*bend t := by
    unfold endTime endPay bend stop
    ring
  linarith only [hh,mul_nonneg (sub_nonneg.mpr R.end_le) hw]

theorem pin_late (ha : 2*endTime t u-1 ≤ a) :
    t - max 0 (endTime t u-a) ≤ pin t u a := by
  have h : t-t*u+2*u = 3*endTime t u-1 := by
    unfold endTime endPay bend stop
    ring
  unfold pin
  rw [ramp_right (by linarith only [R.upper] : t ≤ 2) (R.start_window.trans ha)]
  exact le_min (sub_le_self _ (le_max_left _ _))
    (by linarith only [ha,h,le_max_right (0:ℝ) (endTime t u-a)])

theorem charge (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 2*b ≤ 1+a) :
    L (pin t u) 1 a b ≤ pay t u b-pay t u a := by
  have hv := L_value R.kappa 1 ha hab hb
  rcases le_total b (endTime t u) with h|h
  · rcases le_total b u with hu|hu
    · rw [R.pin_left hu,R.pin_left (hab.trans hu)] at hv
      rwa [R.pay_left hu,R.pay_left (hab.trans hu)]
    rw [R.pay_middle hu h]
    rcases le_total a u with hx|hx
    · have hn := L_upper R.kappa 1 ha hb (show u ∈ Icc a b from ⟨hx,hu⟩)
      rw [R.pin_left hx,R.pin_left le_rfl] at hn
      rw [R.pay_left hx]
      linarith only [hn]
    · rw [R.pay_middle hx (hab.trans h)]
      linarith only [L_quota R.kappa 1 ha hab hb]
  have ht : pin t u b ≤ t := min_le_left _ _
  have hh := R.pin_late (a:=a) (by linarith only [h,hr])
  rw [R.pay_late h]
  rcases le_total a (endTime t u) with hu|hu
  · have hua : u ≤ a := by linarith only [R.start_window,h,hr]
    rw [R.pay_middle hua hu]
    rw [max_eq_right (sub_nonneg.mpr hu)] at hh
    unfold endTime at hh
    linarith only [hv,ht,hh]
  · rw [R.pay_late hu]
    rw [max_eq_left (sub_nonpos.mpr hu)] at hh
    linarith only [hv,ht,hh]

theorem costs (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 2*b ≤ 1+a) :
    space t u (1-a)-space t u (1-b)+L (pin t u) 1 a b ≤ b-a := by
  unfold space
  rw [sub_sub_cancel,sub_sub_cancel]
  linarith only [R.charge ha hab hb hr]

end Range
end Example

end PlanarPins
