import RareLevels.Adaptive
import RareLevels.Weight

/-! One positive first height, two rare columns and one common mass.
The objective and the retained expectation are expressed in the units
used in Lemma 12. The same parameter ρ occurs in the two assumptions. -/

noncomputable section
namespace RareLevels

def margin (u a z x y : ℝ) :=
  x * divided u a + (y-x) * divided u z -
    retained u x * (a^(-u)-z^(-u)) - retained u y * z^(-u)

def tax (u a z : ℝ) := u*slope u z*(1+a)^(u-1)-loss u z

variable {u a b z x y α γ v w ρ : ℝ}

theorem margin_bound (hu : 0 < u) (hu' : u < 1) (ha : 0 < a) (haz : a ≤ z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    margin u a z x y ≤ 1-u + tax u a z*(y-x) := by
  have hz := ha.trans_le haz
  have h₀ : 0 ≤ slope u a - slope u z :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+a)
      (by linarith : 1+a ≤ 1+z) (neg_nonpos.mpr hu.le))
  have h₁ : (x-x^u)*(slope u a-slope u z) ≤ retained u x*(a^(-u)-z^(-u)) :=
    mul_le_mul (le_max_left _ _) (slope_gap hu ha haz) h₀ (le_max_right _ _)
  have h₂ : (y-y^u)*slope u z ≤ retained u y*z^(-u) :=
    mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_nonpos hz (by linarith : z ≤ 1+z) (neg_nonpos.mpr hu.le))
      (slope_pos u hz).le (le_max_right _ _)
  have h₃ := weighted_tangent hu hu' ha haz hx hy
  have h₄ := mul_le_mul_of_nonneg_right (diagonal hu hu' ha) hx
  unfold margin tax
  rw [divided_eq u ha,divided_eq u hz]
  linarith only [h₁,h₂,h₃,h₄]

theorem tax_sum (hu : 0 < u) (hu' : u < 1) (ha : 0 < a) (hb : 0 < b) :
    a*tax u a (a+b) + b*tax u b (a+b) ≤ 0 := by
  have hz := add_pos ha hb
  have h₀ : 0 < 1+(a+b) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (common_row hu hu' ha.le hb.le)
    (slope_pos u hz).le
  have h₂ : slope u (a+b)*(1+(a+b))^u = 1 := by
    rw [slope,Real.rpow_neg h₀.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos h₀ _).ne']
  have h₃ : loss u (a+b)*(a+b)=1-slope u (a+b) := div_mul_cancel₀ _ hz.ne'
  unfold tax
  linarith only [h₁,h₂,h₃]

theorem paired_margin (hu : 0 < u) (hu' : u < 1)
    (ha : 0 < a) (hb : 0 < b)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h₁ : α*(y-x) = ρ*a) (h₂ : γ*(w-v) = ρ*b) :
    α * margin u a (a+b) x y + γ * margin u b (a+b) v w ≤
      (1-u)*(α+γ) := by
  have ha' : a ≤ a+b := by linarith
  have hb' : b ≤ a+b := by linarith
  have h₃ := mul_le_mul_of_nonneg_left (margin_bound hu hu' ha ha' hx hy) hα
  have h₄ := mul_le_mul_of_nonneg_left (margin_bound hu hu' hb hb' hv hw) hγ
  have h₅ := mul_le_mul_of_nonneg_left (tax_sum hu hu' ha hb) hρ
  have he := congrArg (fun t => t*tax u a (a+b)) h₁
  have hf := congrArg (fun t => t*tax u b (a+b)) h₂
  linarith only [h₃,h₄,h₅,he,hf]

end RareLevels
