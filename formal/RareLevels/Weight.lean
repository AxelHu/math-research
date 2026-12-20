import RareLevels.Midpoint

/-!
A second scalar argument for the common row. The weighted tangent
inequality below is also the result of Jensen followed by the tangent
at one. Keeping the two terms separate avoids an extra power.
-/

noncomputable section
namespace RareLevels

def slope (u z : ℝ) := (1+z)^(-u)
def loss (u z : ℝ) := (1-slope u z)/z
def divided (u z : ℝ) := ((1+z)^(1-u)-1)/z

variable {u a z x y : ℝ}

theorem slope_pos (u : ℝ) (ha : 0 < a) : 0 < slope u a :=
  Real.rpow_pos_of_pos (by positivity) _

theorem divided_eq (u : ℝ) (ha : 0 < a) :
    divided u a = slope u a - loss u a := by
  unfold divided loss slope
  rw [sub_eq_add_neg 1 u,Real.rpow_add (by positivity : 0 < 1+a),Real.rpow_one]
  field_simp
  ring

theorem ratio_slope (u : ℝ) (ha : 0 < a) :
    slope u a = a^(-u)*(a/(1+a))^u := by
  have hl : 0 < 1+a := by positivity
  unfold slope
  rw [Real.rpow_neg ha.le,Real.div_rpow ha.le hl.le,Real.rpow_neg hl.le]
  have hp := Real.rpow_pos_of_pos ha u
  have hp' := Real.rpow_pos_of_pos hl u
  field_simp

theorem slope_gap (hu : 0 < u) (ha : 0 < a) (haz : a ≤ z) :
    slope u a - slope u z ≤ a^(-u)-z^(-u) := by
  have hz := ha.trans_le haz
  have h₁ := Real.rpow_le_rpow_of_nonpos ha haz (neg_nonpos.mpr hu.le)
  have h₂ : a/(1+a) ≤ z/(1+z) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [haz]
  have h₃ : a/(1+a) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₄ := Real.rpow_le_rpow (by positivity : 0 ≤ a/(1+a)) h₃ hu.le
  rw [Real.one_rpow] at h₄
  have h₅ := Real.rpow_le_rpow (by positivity : 0 ≤ a/(1+a)) h₂ hu.le
  have h₆ := mul_le_mul_of_nonneg_left
    (sub_le_sub_left h₅ (1:ℝ)) (Real.rpow_nonneg hz.le (-u))
  have h₇ := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₄)
  rw [ratio_slope u ha,ratio_slope u hz]
  linarith only [h₆,h₇]

theorem tangent_one (hu : 0 < u) (hu' : u < 1) (hx : 0 ≤ x) :
    x^u ≤ 1-u+u*x := by
  have h := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ x-1) hu.le hu'.le
  rw [show 1+(x-1)=x by ring] at h
  linarith only [h]

theorem diagonal (hu : 0 < u) (hu' : u < 1) (ha : 0 < a) :
    u*(1+a)⁻¹ ≤ loss u a := by
  have h₀ : 0 < 1+a := by positivity
  have h := tangent_one hu hu' (inv_nonneg.mpr h₀.le)
  unfold loss slope
  rw [Real.inv_rpow h₀.le] at h
  rw [Real.rpow_neg h₀.le,le_div_iff₀ ha]
  have he : (1+a)⁻¹ * (1+a) = 1 := inv_mul_cancel₀ h₀.ne'
  linarith only [h,congrArg (fun t : ℝ => u*t) he]

theorem weighted_tangent (hu : 0 < u) (hu' : u < 1) (ha : 0 < a)
    (haz : a ≤ z) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (slope u a - slope u z)*x^u + slope u z*y^u ≤
      1-u + u*(1+a)⁻¹*x + u*slope u z*(1+a)^(u-1)*(y-x) := by
  have h₀ : 0 < 1+a := by positivity
  have h₁ : 0 < slope u z := slope_pos u (ha.trans_le haz)
  have h₂ : slope u z ≤ slope u a :=
    Real.rpow_le_rpow_of_nonpos h₀ (by linarith : 1+a ≤ 1+z) (neg_nonpos.mpr hu.le)
  have h₃ (r : ℝ) (hr : 0 ≤ r) :
      r^u ≤ (1+a)^u * (1-u+u*(1+a)⁻¹*r) := by
    have h := tangent_one hu hu' (div_nonneg hr h₀.le)
    rw [Real.div_rpow hr h₀.le,div_le_iff₀ (Real.rpow_pos_of_pos h₀ _)] at h
    rw [div_eq_mul_inv] at h
    linarith only [h]
  have hf := mul_le_mul_of_nonneg_left (h₃ x hx) (sub_nonneg.mpr h₂)
  have hg := mul_le_mul_of_nonneg_left (h₃ y hy) h₁.le
  have he : slope u a*(1+a)^u = 1 := by
    rw [slope,Real.rpow_neg h₀.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos h₀ u).ne']
  rw [Real.rpow_sub_one h₀.ne',div_eq_mul_inv]
  linarith only [hf,hg,congrArg (fun t : ℝ => t*(1-u+u*(1+a)⁻¹*x)) he]

end RareLevels
