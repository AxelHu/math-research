import QuarterGap.Telescope
import Mathlib.Tactic.FieldSimp

/-! Optimize the two contact bounds without treating the high rate
as a dimension. -/

noncomputable section

namespace QuarterGap

def envelope (a v : ℝ) := a * v * (1-v) / (1-v+a*v)

theorem entropy_parameter {X : ℝ} (hX : 1 < X) :
    0 < 1-1/X ∧ 1-1/X < 1 := by
  have hX₀ := zero_lt_one.trans hX
  constructor
  · exact sub_pos.mpr ((div_lt_one hX₀).mpr hX)
  · exact sub_lt_self _ (by positivity)

theorem optimize {a v y G : ℝ} (ha : 0 ≤ a) (hv : 0 < v) (hv' : v < 1)
    (h₁ : G ≤ a*v*y) (h₂ : G ≤ (1-v)*(1-y)) :
    G ≤ envelope a v := by
  have ht := sub_pos.mpr hv'
  have hd : 0 < 1-v+a*v := by positivity
  rw [envelope,le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_right h₁ ht.le,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg ha hv.le)]

theorem high_line {B F v u s x z : ℝ}
    (hx : 1 < x) (hB : B = 1-v*u*s) (hz : u*(z-s) = x-1)
    (hh : 1-v*u*z/x ≤ F) :
    B-F ≤ (1-1/x)*v*(1-u*s) := by
  have hx₀ := zero_lt_one.trans hx
  apply (sub_le_sub_left hh B).trans_eq
  rw [hB]
  field_simp
  linarith [congrArg (fun t => v*t) hz]

theorem contact_bound {B F v u s x z y w X : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hv' : v < 1)
    (hx : 1 < x) (hX : x ≤ X) (hy : 0 ≤ y) (hw : 0 ≤ w)
    (hB : B = 1-v*u*s) (hz : u*(z-s) = x-1) (hl : u*(w-s) = y-1)
    (hh : 1-v*u*z/x ≤ F) (hℓ : y-v*u*w ≤ F) :
    B-F ≤ envelope (1-1/X) v := by
  have ha := (entropy_parameter hx).1
  have hA := (entropy_parameter (hx.trans_le hX)).1
  have h₁ : 1-u*s ≤ y := by linarith [mul_nonneg hu.le hw]
  have h₂ : 1-1/x ≤ 1-1/X :=
    sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans hx) hX) 1
  apply optimize (y := y) hA.le hv hv'
  · calc
      _ ≤ (1-1/x)*v*(1-u*s) := high_line hx hB hz hh
      _ ≤ (1-1/x)*v*y := mul_le_mul_of_nonneg_left h₁ (mul_nonneg ha.le hv.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hv.le) hy
  · linarith [congrArg (fun t => v*t) hl]

end QuarterGap
