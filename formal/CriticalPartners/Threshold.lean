import CriticalPartners.Entropy
import Mathlib.Data.Real.Sqrt

/-! Explicit bounds on the entropy sign test. -/

noncomputable section

namespace CriticalPartners

open Real

/-- Binary entropy in bits. -/
def bits (p : ℝ) : ℝ := binEntropy p / log 2

/-- Excess in the window rate at a single scale, before the small signed perturbation. -/
def excess (t u p : ℝ) : ℝ := (t + u ^ 2) * bits p - t

theorem bits_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ bits p :=
  div_nonneg (binEntropy_nonneg hp hp') (log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem bits_le_one (p : ℝ) : bits p ≤ 1 := by
  exact (div_le_one (log_pos (by norm_num : (1 : ℝ) < 2))).mpr binEntropy_le_log_two

theorem scaled_excess (t u p : ℝ) :
    log 2 * excess t u p = log 2 * u ^ 2 - (t + u ^ 2) * (log 2 - binEntropy p) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  unfold excess bits
  field_simp
  ring

theorem bias_square {t : ℝ} (ht : 0 < t) (c u : ℝ) :
    t * (c * u / √t) ^ 2 = c ^ 2 * u ^ 2 := by
  rw [div_pow, sq_sqrt ht.le, mul_pow, mul_div_cancel₀ _ ht.ne']

/-- The critical endpoint is included. The upper bound is negative at every nonzero scale. -/
theorem endpoint_loss {t c u : ℝ} (ht : 0 < t)
    (hc : log 2 ≤ 2 * c ^ 2) (hdom : |c * u / √t| < 2⁻¹) :
    excess t u (2⁻¹ + c * u / √t) ≤ -(u ^ 4) / t := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := bias_square ht c u
  set x := c * u / √t
  have h := (entropy_sandwich hdom).1
  have hmain : log 2 * u ^ 2 ≤ t * (log 2 - binEntropy (2⁻¹ + x)) := by
    calc
      _ ≤ 2 * c ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg u)
      _ = t * (2 * x ^ 2) := by rw [← mul_assoc, show 2 * c ^ 2 * u ^ 2 =
          2 * (c ^ 2 * u ^ 2) by ring, ← hs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h ht.le
  rw [le_div_iff₀ ht, ← mul_le_mul_iff_right₀ hl, ← mul_assoc, scaled_excess]
  have hw := mul_le_mul_of_nonneg_left hmain (show 0 ≤ t + u ^ 2 by positivity)
  linarith only [hw]

/-- An explicit neighbourhood on the positive side of the threshold. -/
theorem subcritical_gain {t c u : ℝ} (ht : 0 < t)
    (hc : 2 * c ^ 2 < log 2) (hdom : |c * u / √t| < 2⁻¹)
    (hsmall : 2 * c ^ 2 * u ^ 2 * (4 * log 2 + 2) ≤ t * (log 2 - 2 * c ^ 2)) :
    (log 2 - 2 * c ^ 2) * u ^ 2 / (2 * log 2) ≤
      excess t u (2⁻¹ + c * u / √t) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hs := bias_square ht c u
  set x := c * u / √t
  have h := (entropy_sandwich hdom).2
  have hz : 0 < 1 - 4 * x ^ 2 := by nlinarith [abs_lt.mp hdom |>.1, abs_lt.mp hdom |>.2]
  have bound :
      (t * (log 2 - 2 * c ^ 2) - c ^ 2 * u ^ 2 * (4 * log 2 + 2)) * u ^ 2 ≤
      (t * (1 - 4 * x ^ 2)) * (log 2 * excess t u (2⁻¹ + x)) := by
    rw [scaled_excess]
    have h₁ := mul_le_mul_of_nonneg_left h
      (show 0 ≤ t * (t + u ^ 2) by positivity)
    have h₂ := congrArg (fun y : ℝ => y * (4 * log 2 * u ^ 2 + 2 * (t + u ^ 2))) hs
    dsimp only at h₂
    linarith only [h₁, h₂]
  rw [div_le_iff₀ (by positivity : 0 < 2 * log 2)]
  apply (mul_le_mul_iff_right₀ (show 0 < t * (1 - 4 * x ^ 2) by positivity)).mp
  have h₃ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg u)
  have h₄ := mul_nonneg (show 0 ≤ t * (log 2 - 2 * c ^ 2) * u ^ 2 from
    mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr hc.le)) (sq_nonneg _)) (sq_nonneg x)
  linarith only [bound, h₃, h₄]

end CriticalPartners
