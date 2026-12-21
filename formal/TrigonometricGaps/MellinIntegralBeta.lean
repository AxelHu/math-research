import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-!
# The real axis of the single-pole Mellin integral

The logistic substitution gives Euler's beta integral at pole parameter
one. Translation then gives the integral for every positive real parameter.
-/

noncomputable section
open Real MeasureTheory Set

namespace TrigonometricGaps.Mellin

private theorem beta_value {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    (∫ t in Ioo (0 : ℝ) 1, t ^ (w - 1) * (1 - t) ^ (-w)) =
      π / sin (π * w) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hbeta : (∫ t in Ioo (0 : ℝ) 1, ((t ^ (w - 1) * (1 - t) ^ (-w) : ℝ) : ℂ)) =
      Complex.betaIntegral w (1 - w) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    rw [show 1 - (w : ℂ) - 1 = -w by ring]
  have h₁ : 0 < (w : ℂ).re := hw
  have h₂ : 0 < (1 - (w : ℂ)).re := by simpa using sub_pos.mpr hw'
  rw [hbeta, Complex.betaIntegral_eq_Gamma_mul_div _ _ h₁ h₂,
    Complex.Gamma_mul_Gamma_one_sub, add_sub_cancel, Complex.Gamma_one, div_one]
  push_cast
  rfl

private theorem logistic_density (w u : ℝ) :
    sigmoid u * (1 - sigmoid u) *
      (sigmoid u ^ (w - 1) * (1 - sigmoid u) ^ (-w)) = exp (w * u) / (exp u + 1) := by
  have hs := sigmoid_pos u
  have ht := sub_pos.mpr (sigmoid_lt_one u)
  have hlog : log (1 - sigmoid u) = log (sigmoid u) - u := by
    rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg, log_mul hs.ne' (exp_ne_zero _), log_exp,
      sub_eq_add_neg]
  rw [rpow_def_of_pos hs, rpow_def_of_pos ht, ← exp_add, hlog,
    show log (sigmoid u) * (w - 1) + (log (sigmoid u) - u) * -w =
      w * u - log (sigmoid u) by ring, exp_sub, exp_log hs]
  calc
    _ = (1 - sigmoid u) * exp (w * u) := by field_simp
    _ = _ := by rw [← sigmoid_neg, sigmoid_def, neg_neg, add_comm, div_eq_inv_mul]

theorem real_pole_one {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    (∫ u : ℝ, exp (w * u) / (exp u + 1)) = π / sin (π * w) := by
  have hsub := integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := sigmoid) (f' := fun u => sigmoid u * (1 - sigmoid u)) MeasurableSet.univ
    (fun u _ => (hasDerivAt_sigmoid u).hasDerivWithinAt) (sigmoid_monotone.monotoneOn _)
    (fun t => t ^ (w - 1) * (1 - t) ^ (-w))
  rw [image_univ, range_sigmoid, setIntegral_univ] at hsub
  simp only [smul_eq_mul, logistic_density] at hsub
  exact hsub.symm.trans (beta_value hw hw')

private theorem real_pole_shift {w : ℝ} (hw : 0 < w) (hw' : w < 1) (s : ℝ) :
    (∫ u : ℝ, exp (w * u) / (exp u + exp s)) =
      π / sin (π * w) * exp ((w - 1) * s) := by
  rw [← integral_add_right_eq_self (fun u => exp (w * u) / (exp u + exp s)) s,
    ← real_pole_one hw hw', ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_add, exp_add, exp_add, sub_mul, one_mul, exp_sub]
  rw [show exp u * exp s + exp s = (exp u + 1) * exp s by ring, div_mul_div_comm]

/-- The parameter `a` will vary over the slit plane. -/
def kernel (w : ℝ) (a : ℂ) (u : ℝ) : ℂ :=
  (exp (w * u) : ℂ) / ((exp u : ℂ) + a)

theorem kernel_real {w : ℝ} (hw : 0 < w) (hw' : w < 1) {a : ℝ} (ha : 0 < a) :
    (∫ u, kernel w (a : ℂ) u) =
      (π / sin (π * w) : ℝ) * Complex.exp (((w - 1 : ℝ) : ℂ) * Complex.log a) := by
  have h := congrArg Complex.ofReal (real_pole_shift hw hw' (log a))
  rw [exp_log ha, ← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_log ha.le] at h
  simpa only [kernel, Complex.ofReal_div, Complex.ofReal_add] using h

theorem kernel_one_integrable {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    Integrable (kernel w 1) := by
  apply Integrable.of_integral_ne_zero
  have hsin := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hw) (mul_lt_of_lt_one_right pi_pos hw')
  have h := kernel_real hw hw' (a := 1) one_pos
  rw [Complex.ofReal_one, Complex.log_one, mul_zero, Complex.exp_zero, mul_one] at h
  exact h.trans_ne (Complex.ofReal_ne_zero.mpr (div_pos pi_pos hsin).ne')

end TrigonometricGaps.Mellin
