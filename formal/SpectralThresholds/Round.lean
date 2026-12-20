import SpectralThresholds.Symbols

/-! Mean, sparsity and error of the nine-symbol alphabet. -/

noncomputable section
namespace SpectralThresholds
open Finset

theorem rounding_mean (z : ℂ) :
    ∑ s, (symbolMass z s : ℂ) * symbolValue s = z := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.re_ofReal_mul, symbolValue]
    simpa only [add_zero, mul_zero, sum_const_zero, digit_mean] using
      symbol_axes z digitValue (fun _ => 0)
  · simp only [Complex.im_sum, Complex.im_ofReal_mul, symbolValue]
    simpa only [zero_add, mul_zero, sum_const_zero, digit_mean] using
      symbol_axes z (fun _ => 0) digitValue

lemma sum_abs_parts (z : ℂ) : |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [sq_nonneg (|z.re|-|z.im|), sq_abs z.re, sq_abs z.im]

theorem rounding_sparse (z : ℂ) :
    1 - symbolMass z (0, 0) ≤ Real.sqrt 2 / 2 * ‖z‖ := by
  change 1 - (1-|z.re|/2) * (1-|z.im|/2) ≤ _
  linarith only [sum_abs_parts z, mul_nonneg (abs_nonneg z.re) (abs_nonneg z.im)]

theorem rounding_second (z v : ℂ) :
    ∑ s, symbolMass z s * ‖symbolValue s - v‖^2 =
      ‖z - v‖^2 + (2*(|z.re| + |z.im|) - ‖z‖^2) := by
  have h := symbol_axes z (fun i => (digitValue i - v.re)^2)
    (fun i => (digitValue i - v.im)^2)
  rw [digit_error, digit_error] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    symbolValue, ← sq]
  rw [h]
  ring

theorem rounding_bound (z v : ℂ) :
    ∑ s, symbolMass z s * ‖symbolValue s - v‖^2 ≤
      ‖z - v‖^2 + 2 * Real.sqrt 2 * ‖z‖ := by
  rw [rounding_second]
  linarith only [sum_abs_parts z, sq_nonneg ‖z‖]

end SpectralThresholds
