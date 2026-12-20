import SeparatedIndicators.Multiplier

/-!
Successive differences of the fitted multiplier, with the exponentially
small earlier tail removed. On an even prefix the sign is decided by
one explicit level. All formulas are exact.
-/

noncomputable section
namespace SeparatedIndicators.Window

def profile (t T U e : ℝ) :=
  (1-T)*(1-U)/((1-t)*(1+T*U)) - e/T*((1-T^2)/(1-(T*U)^2))

def evenLevel (t A : ℝ) :=
  t*A^2*(1-(t*A)^2)/(1+t*A^2)

theorem profile_step {t A C : ℝ} (ht : 0 < t) (lt : t < 1) (ha : 0 < A)
    (hc : 0 < C) (hz : t*A*C < 1) (e : ℝ) :
    profile t (t*A) C e - profile t A (t*C) e =
      (A-C)/(1+t*A*C) - e*(1-t)*(1/(t*A)+A)/(1-(t*A*C)^2) := by
  have h₁ := sub_pos.mpr lt
  have h₂ : 0 < 1-(t*A*C)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz) (add_pos zero_lt_one (mul_pos (mul_pos ht ha) hc))]
  unfold profile
  rw [show A*(t*C) = t*A*C by ring]
  field_simp
  ring

theorem even_step {t A : ℝ} (ht : 0 < t) (lt : t < 1) (ha : 0 < A)
    (hz : (t*A)^2 < 1) (e : ℝ) :
    profile t (t*A) (t*A) e - profile t A (t*(t*A)) e =
      (1-t)*(1/(t*A)+A)/(1-((t*A)^2)^2)*(evenLevel t A - e) := by
  rw [profile_step ht lt ha (mul_pos ht ha) (by rwa [← sq]),← sq (t*A)]
  have h₂ := sub_pos.mpr hz
  rw [show 1-((t*A)^2)^2=(1-(t*A)^2)*(1+(t*A)^2) by ring]
  unfold evenLevel
  rw [mul_pow] at h₂ ⊢
  set z := 1-t^2*A^2
  field_simp [h₂.ne']

theorem even_sign {t A : ℝ} (ht : 0 < t) (lt : t < 1) (ha : 0 < A)
    (hz : (t*A)^2 < 1) (e : ℝ) :
    profile t (t*A) (t*A) e < profile t A (t*(t*A)) e ↔ evenLevel t A < e := by
  rw [← sub_neg,even_step ht lt ha hz]
  have h₁ := sub_pos.mpr lt
  have h₂ : 0 < 1-((t*A)^2)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hz) (add_pos_of_pos_of_nonneg zero_lt_one
      (sq_nonneg (t*A)))]
  have hm : 0 < (1-t)*(1/(t*A)+A)/(1-((t*A)^2)^2) := by positivity
  constructor
  · intro he
    by_contra! he'
    exact (mul_nonneg hm.le (sub_nonneg.mpr he')).not_gt he
  · intro he
    exact mul_neg_of_pos_of_neg hm (sub_neg.mpr he)

theorem threshold_expansion (n N m c g : ℝ) (hn : 0 < N) :
    n*(n/N-1) - (m+2*n/N) + c*g*(n/N)^2 =
      (n-N-m-2+c*g) + ((n-N)-2+c*g*(n/N+1))*(n/N-1) := by
  field_simp
  ring

end SeparatedIndicators.Window
