import EntropySubgroups.Profile.Discount

/-!
# Combining the two positive costs

One of the theta correction and the cost of a lift has an exponent
controlled by the distance to an endpoint of the entropy interval.
-/

noncomputable section
open Real
namespace EntropySubgroups.Loss
open Profile

variable {c C k K L s d R b u v : ℝ}

private theorem compare_cost (hd : 0 ≤ d) (hk : 0 < K) (h : d ≤ L * exp R)
    (he : K*L^2 ≤ C) :
    exp (-C*(exp R)^2) ≤ exp (-K*d^2) := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd h 2) hk.le
  rw [mul_pow] at h₁
  apply exp_le_exp.mpr
  linarith only [h₁, mul_le_mul_of_nonneg_right he (sq_nonneg (exp R))]

theorem cost_lower (hs : 0 < s) (hd : 0 ≤ d) (hk : 0 < k) (hK : 0 < K)
    (h₁ : c ≤ k/16) (h₂ : c ≤ 1/64)
    (h₃ : K*L^2 ≤ C) (h₄ : L^2 ≤ C)
    (halt : s ≤ L * exp R ∨ d ≤ L * exp R)
    (hb : exp (-(2*|u-v|))/8 ≤ b) :
    discount c C u v R ≤ b * (k * exp (-K*s^2) / 2 + exp (-(d^2)) / 8) := by
  let z := exp (-(2*|u-v|))
  have hz : 0 < z := exp_pos _
  have hb' : 0 ≤ b := (by positivity : 0 ≤ z/8).trans hb
  change c * z * exp (-C*(exp R)^2) ≤ _
  rw [mul_add]
  rcases halt with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hle : c * z ≤ b*k/2 := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hz.le, mul_le_mul_of_nonneg_right hb hk.le]
    refine (mul_le_mul hle (compare_cost hs.le hK h h₃) (exp_pos _).le (by positivity)).trans ?_
    exact le_of_eq (by ring)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have hle : c * z ≤ b/8 := by
      linarith only [mul_le_mul_of_nonneg_right h₂ hz.le, hb]
    have he := compare_cost hd zero_lt_one h (by simpa using h₄ : 1*L^2 ≤ C)
    rw [neg_one_mul] at he
    refine (mul_le_mul hle he (exp_pos _).le (by positivity)).trans ?_
    exact le_of_eq (by ring)

end EntropySubgroups.Loss
