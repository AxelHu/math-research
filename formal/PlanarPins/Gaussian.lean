import PlanarPins.Scale
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod

/-! The Gaussian transform with the normalization used by the positive trace comparison. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

def gauss (U r : ℝ) := exp (-π*(r/U)^2)
def wave (v r : ℝ) := cos (2*π*v*r)

theorem gauss_pos (U r : ℝ) : 0 < gauss U r := exp_pos _

theorem gauss_le_one (U r : ℝ) : gauss U r ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _))

theorem gauss_integrable {U : ℝ} (h : 0 < U) : Integrable (gauss U) volume :=
  (integrable_exp_neg_mul_sq pi_pos).comp_div h.ne'

theorem gauss_mass {U : ℝ} (h : 0 < U) : (∫ r, gauss U r) = U := by
  have e := Measure.integral_comp_div (fun r : ℝ => exp (-π*r^2)) U
  rw [integral_gaussian,div_self pi_ne_zero,sqrt_one,smul_eq_mul,mul_one,abs_of_pos h] at e
  exact e

open Complex (I) in
theorem cos_transform (v : ℝ) :
    (∫ r : ℝ, wave v r*exp (-π*r^2)) = exp (-π*v^2) := by
  let g : ℝ → ℂ := fun r =>
    Complex.exp (I*(↑(2*π*v:ℝ))*r)*Complex.exp (-π*(r:ℂ)^2)
  have h (r : ℝ) : g r =
      Complex.exp (↑(2*π*v*r:ℝ)*I)*↑(exp (-π*r^2)) := by
    unfold g
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  have hi : Integrable g volume := by
    have hc : Continuous g := by unfold g; fun_prop
    apply (integrable_exp_neg_mul_sq pi_pos).mono' hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun r => by
      rw [h,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (exp_pos _),one_mul]
  have hh := fourierIntegral_gaussian (b:=(π:ℂ)) (by simpa using pi_pos) (↑(2*π*v:ℝ))
  change (∫ r, g r) = _ at hh
  have hs : -(↑(2*π*v:ℝ):ℂ)^2/(4*π) = ↑(-π*v^2) := by
    have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    push_cast
    field_simp
    ring
  rw [div_self (Complex.ofReal_ne_zero.mpr pi_ne_zero),Complex.one_cpow,
    one_mul,hs,←Complex.ofReal_exp] at hh
  have hw := integral_re hi
  have hw' : (∫ r, RCLike.re (g r)) = exp (-π*v^2) :=
    hw.trans ((congrArg Complex.re hh).trans (Complex.ofReal_re _))
  rw [←hw']

  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    dsimp only
    rw [h]
    simp [Complex.mul_re,Complex.exp_re,wave,-Complex.ofReal_exp]

theorem transform {U : ℝ} (h : 0 < U) (v : ℝ) :
    (∫ r, wave v r*gauss U r) = U*exp (-π*(v*U)^2) := by
  have e := Measure.integral_comp_div (fun r => wave (v*U) r*exp (-π*r^2)) U
  rw [cos_transform,abs_of_pos h,smul_eq_mul] at e
  rw [←e]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun r => by
    have eq : wave (v*U) (r/U) = wave v r := by unfold wave; congr 1;field_simp
    dsimp only
    rw [eq];rfl

end Trace

end PlanarPins
