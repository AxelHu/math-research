import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp quadratic coefficient for the binary entropy loss.
The logarithms in Real.binEntropy are natural. -/

noncomputable section

namespace CriticalPartners

open Set Real

/-- The second-order remainder at the fair bit, using two mean value theorems. -/
theorem entropy_remainder_of_pos {x : ℝ} (hx : 0 < x) (hsmall : x < 2⁻¹) :
    ∃ z ∈ Ioo 0 x, (log 2 - binEntropy (2⁻¹ + x)) * (1 - 4 * z ^ 2) = 2 * x ^ 2 := by
  let F (s : ℝ) := binEntropy (2⁻¹ + s)
  let G (s : ℝ) := log (2⁻¹ - s) - log (2⁻¹ + s)
  have hder (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) x) : HasDerivAt F (G s) s := by
    have h₀ : (2 : ℝ)⁻¹ + s ≠ 0 := by linarith [hs.1]
    have h₁ : (2 : ℝ)⁻¹ + s ≠ 1 := by linarith [hs.2]
    have h := (hasDerivAt_binEntropy h₀ h₁).comp s ((hasDerivAt_id' s).const_add (2 : ℝ)⁻¹)
    rw [mul_one, show 1 - ((2 : ℝ)⁻¹ + s) = 2⁻¹ - s by ring] at h
    exact h
  have hfc : ContinuousOn F (Icc 0 x) :=
    (binEntropy_continuous.comp (continuous_const.add continuous_id')).continuousOn
  have hpow (s : ℝ) (_hs : s ∈ Ioo (0 : ℝ) x) :
      HasDerivAt (fun r : ℝ => r ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_id' s).pow 2
  obtain ⟨u, hu, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F G hx hfc hder
    (fun r : ℝ => r ^ 2) (fun r => 2 * r) (by fun_prop) hpow
  have hG (s : ℝ) (hs : s ∈ Icc (0 : ℝ) u) :
      HasDerivAt G (-4 / (1 - 4 * s ^ 2)) s := by
    have ha : (2 : ℝ)⁻¹ - s ≠ 0 := by linarith [hs.2, hu.2]
    have hb : (2 : ℝ)⁻¹ + s ≠ 0 := by linarith [hs.1]
    have hd : 1 - 4 * s ^ 2 ≠ 0 := by
      rw [show 1 - 4 * s ^ 2 = 4 * (2⁻¹ - s) * (2⁻¹ + s) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hb
    have h := (((hasDerivAt_id' s).const_sub (2 : ℝ)⁻¹).log ha).sub
      (((hasDerivAt_id' s).const_add (2 : ℝ)⁻¹).log hb)
    convert h using 1
    rw [div_sub_div _ _ ha hb, div_eq_div_iff hd (mul_ne_zero ha hb)]
    ring
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_slope G
    (fun r => -4 / (1 - 4 * r ^ 2)) hu.1
    (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
    (fun s hs => hG s (Ioo_subset_Icc_self hs))
  have hpos : 0 < 1 - 4 * z ^ 2 := by
    nlinarith [hz.1, hz.2, hu.2]
  have hzero : G 0 = 0 := by simp [G]
  rw [hzero, sub_zero, sub_zero, div_eq_div_iff hpos.ne' hu.1.ne'] at hz'
  rw [show F 0 = log 2 by simp [F], zero_pow (by norm_num : 2 ≠ 0), sub_zero] at he
  refine ⟨z, ⟨hz.1, hz.2.trans hu.2⟩, ?_⟩
  change (log 2 - F x) * (1 - 4 * z ^ 2) = 2 * x ^ 2
  apply mul_left_cancel₀ (show 2 * u ≠ 0 by exact mul_ne_zero two_ne_zero hu.1.ne')
  linear_combination (1 - 4 * z ^ 2) * he + x ^ 2 * hz'

/-- Both signs are covered, including the fair bit. -/
theorem entropy_sandwich {x : ℝ} (hx : |x| < 2⁻¹) :
    2 * x ^ 2 ≤ log 2 - binEntropy (2⁻¹ + x) ∧
    (log 2 - binEntropy (2⁻¹ + x)) * (1 - 4 * x ^ 2) ≤ 2 * x ^ 2 := by
  by_cases hz : x = 0
  · simp [hz]
  obtain ⟨z, hz', he⟩ := entropy_remainder_of_pos (abs_pos.mpr hz) hx
  have hsym : binEntropy (2⁻¹ + |x|) = binEntropy (2⁻¹ + x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← sub_eq_add_neg, ← binEntropy_two_inv_add]
  rw [hsym, sq_abs] at he
  have hd : 0 ≤ log 2 - binEntropy (2⁻¹ + x) := sub_nonneg.mpr binEntropy_le_log_two
  have hzz : z ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hz'.1.le hz'.2.le 2
  constructor
  · nlinarith [mul_nonneg hd (sq_nonneg z)]
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr hzz)]

end CriticalPartners
