import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Consequences of the comparison of two Gaussian noises

We use bits and logarithmic resolution t, so the signal multiplier is
2^t. Only the trace of the matrix comparison is needed here. This file
starts from the derivative identities and that trace inequality.
-/

open Finset Real

noncomputable section

namespace EntropySlopes

/-- The expression obtained from one eigenvalue of the score covariance
on changing the noise variance by a factor 2^(2h). -/
def noisier (h x : ℝ) := ((2:ℝ)^(2*h) * x) / (1 + ((2:ℝ)^(2*h)-1)*x)

private theorem log_two_half : (1/2:ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
    (by norm_num)

private theorem factor_gain {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/2) :
    h/2 * (2:ℝ)^(2*h) ≤ (2:ℝ)^(2*h) - 1 := by
  have he : h + 1 ≤ (2:ℝ)^(2*h) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (show h+1 ≤ Real.log 2 * (2*h)+1 by
      linarith only [mul_le_mul_of_nonneg_right log_two_half hh]).trans (Real.add_one_le_exp _)
  have h₁ := mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ 1 - h/2)
  nlinarith only [h₁, mul_nonneg hh (show 0 ≤ 1-h by linarith)]

theorem noisier_gain {h x : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 1/2)
    (hx : x ∈ Set.Icc (0:ℝ) 1) :
    x + h/2 * (x*(1-x)) ≤ noisier h x := by
  let a := (2:ℝ)^(2*h)
  have ha : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
  have han := sub_nonneg.mpr ha
  have hden : 0 < 1+(a-1)*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg han hx.1)
  have hle : 1+(a-1)*x ≤ a := by
    linarith only [mul_le_of_le_one_right han hx.2]
  have hfac := (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ h/2)).trans
    (factor_gain hh hh')
  apply (le_div_iff₀ hden).mpr
  change (x + h/2 * (x*(1-x))) * (1+(a-1)*x) ≤ a*x
  linarith only [mul_le_mul_of_nonneg_right hfac (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]

/-- The entropy, its addition deficit, and the score data on the whole
real scale axis. The third and fourth fields are their derivatives. -/
structure NoiseCurve (d : ℕ) where
  entropy : ℝ → ℝ
  deficit : ℝ → ℝ
  slope : ℝ → ℝ
  rate : ℝ → ℝ
  eig : ℝ → Fin d → ℝ
  entropy_deriv : ∀ t, HasDerivAt entropy (slope t) t
  deficit_deriv : ∀ t, HasDerivAt deficit (rate t) t
  rate_nonneg : ∀ t, 0 ≤ rate t
  eig_range : ∀ t i, eig t i ∈ Set.Icc (0:ℝ) 1
  slope_trace : ∀ t, slope t = d - ∑ i, eig t i
  trace : ∀ t u, u ≤ t → t-u ≤ 1/2 →
    (∑ i, noisier (t-u) (eig t i)) ≤ (∑ i, eig u i) + 8 * rate t

namespace NoiseCurve

variable {d : ℕ} (A : NoiseCurve d)

def variance (t : ℝ) := ∑ i, A.eig t i * (1 - A.eig t i)

theorem slope_bounds (t : ℝ) : A.slope t ∈ Set.Icc (0:ℝ) d := by
  rw [A.slope_trace]
  constructor
  · apply sub_nonneg.mpr
    have h := sum_le_sum (s := univ) (fun i _ => (A.eig_range t i).2)
    simpa using h
  · exact sub_le_self _ (sum_nonneg fun i _ => (A.eig_range t i).1)

theorem variance_nonneg (t : ℝ) : 0 ≤ A.variance t := by
  exact sum_nonneg fun i _ =>
    mul_nonneg (A.eig_range t i).1 (sub_nonneg.mpr (A.eig_range t i).2)

theorem drift {u t : ℝ} (hu : u ≤ t) (ht : t-u ≤ 1/2) :
    A.slope u + (t-u)/2 * A.variance t ≤ A.slope t + 8 * A.rate t := by
  have h := sum_le_sum (s := univ) (fun i _ =>
    noisier_gain (sub_nonneg.mpr hu) ht (A.eig_range t i))
  rw [sum_add_distrib, ← mul_sum] at h
  rw [A.slope_trace, A.slope_trace t, variance]
  linarith only [h, A.trace t u hu ht]

theorem integer_near (t : ℝ) : ∃ k : ℤ,
    |A.slope t - (k:ℝ)| ≤ 2 * A.variance t := by
  let b (i : Fin d) : ℤ := if A.eig t i ≤ 1/2 then 1 else 0
  have h (i : Fin d) : |(1 - A.eig t i) - (b i:ℝ)| ≤
      2 * (A.eig t i * (1-A.eig t i)) := by
    obtain ⟨h₀,h₁⟩ := A.eig_range t i
    by_cases hi : A.eig t i ≤ 1/2
    · rw [show b i = 1 from if_pos hi, Int.cast_one]
      apply abs_le.mpr
      constructor <;> nlinarith
    · rw [show b i = 0 from if_neg hi, Int.cast_zero]
      apply abs_le.mpr
      constructor <;> nlinarith
  refine ⟨∑ i, b i,?_⟩
  have hs : A.slope t = ∑ i, (1 - A.eig t i) := by
    rw [A.slope_trace, sum_sub_distrib]
    simp
  rw [hs, Int.cast_sum, ← sum_sub_distrib, variance, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

end NoiseCurve
end EntropySlopes
