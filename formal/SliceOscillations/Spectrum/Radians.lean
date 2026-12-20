import SliceOscillations.Spectrum.SpectralIdentity
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The real part of a character depends only on the unsigned arc
length. The norm on the period-2π circle measures that length in radians. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Radians

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Real

theorem representative (x : Torus) :
    ∃ a : ℝ, (a : Torus) = x ∧ ‖x‖ = |a| := by
  obtain ⟨a⟩ := x
  change ∃ b : ℝ, (b : Torus) = (a : Torus) ∧ ‖(a : Torus)‖ = |b|
  let k := round ((2*π)⁻¹ * a)
  refine ⟨a - k • (2*π),?_,?_⟩
  · rw [AddCircle.coe_sub,AddCircle.coe_zsmul,AddCircle.coe_period,smul_zero,sub_zero]
  rw [zsmul_eq_mul]
  exact AddCircle.norm_eq _

theorem cos (j : ℤ) (x : Torus) :
    (fourier j x).re = Real.cos (|(j:ℝ)| * ‖x‖) := by
  obtain ⟨a,eq,h⟩ := representative x
  rw [h,← abs_mul,Real.cos_abs,← eq,fourier_apply,← AddCircle.coe_zsmul,zsmul_eq_mul]
  rw [AddCircle.toCircle_apply_mk,div_self Real.two_pi_pos.ne',one_mul,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]

theorem small {x : ℝ} (p : 0 ≤ x) (b : x ≤ π) :
    (2 / π ^ 2) * x^2 ≤ 1 - Real.cos x := by
  have h : x / π ≤ Real.sin (x/2) := by
    convert Real.mul_le_sin (x := x/2) (div_nonneg p (by norm_num)) (by linarith) using 1
    ring
  have a := pow_le_pow_left₀ (div_nonneg p Real.pi_pos.le) h 2
  have k := Real.cos_two_mul_eq_one_sub (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at k
  rw [div_pow] at a
  rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [k,sub_sub_cancel]
  exact mul_le_mul_of_nonneg_left a (by norm_num)

theorem upper {x : ℝ} (p : π/2 ≤ x) (b : x ≤ π + π/2) :
    1 ≤ 1 - Real.cos x := by
  have h := Real.cos_nonpos_of_pi_div_two_le_of_le p b
  linarith

end SliceOscillations.Spectrum.Radians
