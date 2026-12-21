import BarrierPhase.Width

/-!
# The interval profile and the signs just beyond the endpoints
-/

namespace BarrierPhase

open Real

noncomputable section

def profile (w A x : ℝ) := wave w⁻¹ A x

theorem profile_formula (w A x : ℝ) :
    profile w A x = w*sin (π*w⁻¹*x) + A*sin (π*w⁻¹*x)^2 := by
  simp only [profile,wave,inv_inv]

private theorem half_interval {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hx' : x ≤ w/2) :
    2*x ≤ w*sin (π*w⁻¹*x) ∧ w*sin (π*w⁻¹*x) ≤ 4*x := by
  have hp := pi_pos
  have ha : 0 ≤ π*w⁻¹*x := by positivity
  have hb : π*w⁻¹*x ≤ π/2 := by
    field_simp
    linarith
  constructor
  · calc
      _ = w*(2/π*(π*w⁻¹*x)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_sin ha hb) hw.le
  · calc
      _ ≤ w*(π*w⁻¹*x) := mul_le_mul_of_nonneg_left (sin_le ha) hw.le
      _ = π*x := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right pi_lt_four.le hx

theorem interval_sine {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hx' : x ≤ w) :
    2*min x (w-x) ≤ w*sin (π*w⁻¹*x) ∧ w*sin (π*w⁻¹*x) ≤ 4*min x (w-x) := by
  rcases le_total x (w/2) with h|h
  · rw [min_eq_left (by linarith : x ≤ w-x)]
    exact half_interval hw hx h
  · rw [min_eq_right (by linarith : w-x ≤ x)]
    have H := half_interval hw (sub_nonneg.mpr hx') (show w-x ≤ w/2 by linarith)
    rw [show π*w⁻¹*(w-x) = π-π*w⁻¹*x by field_simp, sin_pi_sub] at H
    exact H

theorem interval_nonneg {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hx' : x ≤ w) :
    0 ≤ sin (π*w⁻¹*x) := by
  apply nonneg_of_mul_nonneg_right _ hw
  exact le_trans (by have := sub_nonneg.mpr hx'; positivity) (interval_sine hw hx hx').1

private theorem correction {w A s : ℝ} (hw : 2*|A| ≤ w) (hs : |s| ≤ 1) :
    |A*s^2| ≤ w*|s|/2 := by
  rw [abs_mul,abs_pow,sq]
  have h := mul_le_of_le_one_right (abs_nonneg s) hs
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg A),
    mul_le_mul_of_nonneg_right hw (abs_nonneg s)]

theorem interval_profile {w A x : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hx : 0 ≤ x) (hx' : x ≤ w) :
    min x (w-x) ≤ profile w A x ∧ profile w A x ≤ 8*min x (w-x) := by
  have hb := correction ha (abs_sin_le_one (π*w⁻¹*x))
  rw [abs_of_nonneg (interval_nonneg hw hx hx')] at hb
  obtain ⟨h₁,h₂⟩ := interval_sine hw hx hx'
  rw [profile_formula]
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem profile_before {w A x : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hx : -(w/2) ≤ x) (hx' : x ≤ 0) : profile w A x ≤ x := by
  have h := (half_interval hw (neg_nonneg.mpr hx') (by linarith)).1
  rw [mul_neg _ x,mul_neg (π*w⁻¹) x,sin_neg] at h
  have hs : sin (π*w⁻¹*x) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hw
    linarith
  have hb := correction ha (abs_sin_le_one (π*w⁻¹*x))
  rw [abs_of_nonpos hs] at hb
  rw [profile_formula]
  linarith [(abs_le.mp hb).2]

theorem profile_after {w A x : ℝ} (hw : 0 < w) (ha : 2*|A| ≤ w)
    (hx : w ≤ x) (hx' : x ≤ w+w/2) : profile w A x ≤ 0 := by
  have hs : sin (π*w⁻¹*x) ≤ 0 := by
    rw [show π*w⁻¹*x = π*w⁻¹*(x-w)+π by field_simp; ring,sin_add_pi]
    exact neg_nonpos.mpr (interval_nonneg hw (sub_nonneg.mpr hx) (by linarith))
  have hb := correction ha (abs_sin_le_one (π*w⁻¹*x))
  rw [abs_of_nonpos hs] at hb
  rw [profile_formula]
  linarith [(abs_le.mp hb).2,mul_nonpos_of_nonneg_of_nonpos hw.le hs]

end

end BarrierPhase
