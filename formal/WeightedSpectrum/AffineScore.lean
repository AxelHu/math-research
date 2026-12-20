import WeightedSpectrum.AffineFunctionals

/-! A uniform strict lower bound for the trial law at every nonzero
level, including levels that are not divisible by three. -/

noncomputable section
namespace WeightedSpectrum.Affine.System
variable (S : System)

def lowerFloor (α : ℝ) : ℝ :=
  1 + Real.log (α*(1-α)^2) / (16 * Real.log ((S.a : ℝ)*S.b))

theorem product_log_pos : 0 < Real.log ((S.a : ℝ)*S.b) := by
  have ha : 1 < S.a := by have := S.d_lt; have := S.d_two; omega
  have hb : 1 < S.b := ha.trans S.a_lt
  have ha' : (1 : ℝ) < S.a := by exact_mod_cast ha
  have hb' : (1 : ℝ) < S.b := by exact_mod_cast hb
  exact Real.log_pos (one_lt_mul_of_lt_of_le ha' hb'.le)

theorem lowerFloor_lt {α : ℝ} (hα : 0 < α) (hβ : α < 1)
    (test : S.LowerTest α) : 11/16 < S.lowerFloor α := by
  have ha := S.a_real
  have hb := S.b_real
  have hd := sub_pos.mpr hβ
  have hpos := S.product_log_pos
  have h := Real.log_pos test
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
  push_cast at h
  unfold lowerFloor
  field_simp
  linarith only [h]

theorem trial_score (hc : Nat.Coprime S.a S.b) (hs : S.b < S.a^2)
    (hsq : S.a = S.d^2) {α : ℝ} (hα : 0 < α) (hβ : α < 1)
    {n : ℕ} (hn : 0 < n) :
    S.lowerFloor α ≤ score (S.trial n) (S.trialMass n) (S.reference α n) := by
  have hp := S.product_log_pos
  have ht : 0 < duration (S.trial n) (S.trialMass n) := by
    rw [S.trial_duration hc hs hn]
    positivity
  have hsat := (one_le_div ht).mpr (S.trial_entropy hc hs hsq hn)
  rw [score, min_eq_left hsat, S.trial_duration hc hs hn, lowerFloor]
  have hkl := S.trial_divergence hc hs hα hβ hn
  field_simp
  linarith only [hkl]

end WeightedSpectrum.Affine.System
