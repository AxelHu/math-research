import SharpRemainder.Triple

/-! Control of the terms beyond degree four. No division by a mass
occurs in the estimate, so vanishing correction and arbitrarily long
tails are allowed. -/

noncomputable section
namespace SharpRemainder

def rest (a b e P w f : ℝ) : ℝ :=
  P*(w-e-b*e-f)/2 + P*(3*(b-a)+2*P)*(w-e)/12 - e*P*w/2 + (P*w)^2/12

variable {a b e P w f : ℝ}

theorem rest_large (ha : a ≤ b) (hb : 0 ≤ b) (he : 2*e ≤ b^2)
    (hp : 0 ≤ P) (hw : 0 ≤ w) (hf : 0 ≤ f) (hc : e+f ≤ (1-b)*w) :
    0 ≤ rest a b e P w f := by
  have hmin : b*w ≤ w-e := by linarith
  have hm : 0 ≤ 3*(b-a)+2*P := by linarith
  have hmain : e*w ≤ w-e-b*e-f := by
    linarith [mul_le_mul_of_nonneg_right he hw, mul_le_mul_of_nonneg_left hmin hb,
      mul_nonneg (sq_nonneg b) hw]
  have hwe : 0 ≤ w-e := le_trans (by positivity) hmin
  unfold rest
  linarith [mul_le_mul_of_nonneg_left hmain hp,
    mul_nonneg (mul_nonneg hp hm) hwe, sq_nonneg (P*w)]

theorem rest_small (ha : b ≤ a) (hb : 0 ≤ b)
    (he : 2*e ≤ b^2) (hp : a-b ≤ P) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hc : e+f ≤ (1-b)*w) (hd : w-e ≤ 2*b*w) :
    -(a+b)^2*P*w/16 ≤ rest a b e P w f := by
  have hp' : 0 ≤ P := by linarith
  have hwe : 0 ≤ w-e := by linarith [mul_nonneg hb hw]
  have hmain : 0 ≤ w-e-b*e-f := by linarith [mul_nonneg hb hwe]
  have hm : 0 ≤ 3*(b-a)+2*P+(a-b) := by linarith
  have ham : 0 ≤ a-b := by linarith
  have hpos : 0 ≤ 3*a+b := by linarith
  have hbnd := mul_nonneg (mul_nonneg ham hpos) (mul_nonneg hp' hw)
  have hl := mul_nonneg (mul_nonneg hp' hm) hwe
  have hl' := mul_le_mul_of_nonneg_left hd (mul_nonneg hp' ham)
  have hr := mul_le_mul_of_nonneg_right he (mul_nonneg hp' hw)
  unfold rest
  linarith [mul_nonneg hp' hmain, sq_nonneg (P*w)]

theorem rest_lower (hb : 0 ≤ b) (he : 2*e ≤ b^2)
    (hp : 0 ≤ P) (hb' : a-b ≤ P) (hw : 0 ≤ w) (hf : 0 ≤ f)
    (hc : e+f ≤ (1-b)*w) (hd : w-e ≤ 2*b*w) :
    -(a+b)^2*P*w/16 ≤ rest a b e P w f := by
  rcases le_total a b with h|h
  · apply le_trans _ (rest_large h hb he hp hw hf hc)
    linarith [show 0 ≤ (a+b)^2*P*w by positivity]
  · exact rest_small h hb he hb' hw hf hc hd

end SharpRemainder
