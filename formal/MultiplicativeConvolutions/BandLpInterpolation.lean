import MultiplicativeConvolutions.DyadicAbsoluteContinuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Interpolate the actual L¹ mass with the pointwise bound, including on an infinite reference volume. -/
noncomputable section
namespace MultiplicativeConvolutions.BandLpInterpolation
open Filter MeasureTheory
open scoped ENNReal
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {ν : Measure X}

theorem interpolate {f : X→E} (hf : Integrable f ν) {A B η : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hη : 0≤η)
    (h₁ : (∫ x, ‖f x‖ ∂ν)≤A) (hbound : ∀ᵐ x ∂ν, ‖f x‖≤B) :
    eLpNorm f (ENNReal.ofReal (1+η)) ν ≤ ENNReal.ofReal ((B^η*A)^(1/(1+η))) := by
  have hp : 0<1+η := by linarith
  have hp' : 0≤1/(1+η) := by positivity
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le, ←ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hB _) hA) hp']
  apply ENNReal.rpow_le_rpow _ hp'
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (B^η)*‖f x‖ₑ ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with x hx
      rw [ENNReal.rpow_add_of_nonneg _ _ zero_le_one hη,ENNReal.rpow_one,mul_comm,
        ←ENNReal.ofReal_rpow_of_nonneg hB hη]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx) hη) le_rfl
    _ = ENNReal.ofReal (B^η)*(ENNReal.ofReal (∫ x,‖f x‖ ∂ν)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ofReal_integral_norm_eq_lintegral_enorm hf]
    _ ≤ _ := by rw [ENNReal.ofReal_mul (Real.rpow_nonneg hB _)];gcongr

theorem geometric {f : ℕ→X→E} (hf : ∀ n,Integrable (f n) ν) {A B q v η : ℝ}
    (hA : 0≤A) (hB : 0≤B) (hq : 0≤q) (hv : 0≤v) (hη : 0<η) (hsmall : v^η*q<1)
    (h₁ : ∀ᶠ n in atTop,(∫ x,‖f n x‖ ∂ν)≤A*q^n) (hbound : ∀ n,∀ᵐ x ∂ν,‖f n x‖≤B*v^n) :
    ∃ (C w : ℝ),0≤C ∧ 0≤w ∧ w<1 ∧ ∀ᶠ n in atTop,
      eLpNorm (f n) (ENNReal.ofReal (1+η)) ν≤ENNReal.ofReal (C*w^n) := by
  let u:=1/(1+η)
  have hu : 0<u := by dsimp [u];positivity
  have hm:=mul_nonneg (Real.rpow_nonneg hv η) hq
  refine ⟨(B^η*A)^u,(v^η*q)^u,Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hB _) hA) _,
    Real.rpow_nonneg hm _,Real.rpow_lt_one hm hsmall hu,?_⟩
  filter_upwards [h₁] with n hn
  have H := interpolate (hf n) (mul_nonneg hA (pow_nonneg hq n)) (mul_nonneg hB (pow_nonneg hv n))
    hη.le hn (hbound n)
  change _ ≤ ENNReal.ofReal (((B*v^n)^η*(A*q^n))^u) at H
  convert H using 2
  rw [Real.mul_rpow hB (pow_nonneg hv n),←Real.rpow_natCast_mul hv, mul_comm (n:ℝ) η,Real.rpow_mul_natCast hv]
  rw [show B^η*(v^η)^n*(A*q^n)=(B^η*A)*(v^η*q)^n by rw [mul_pow];ring,
    Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hB _) hA) (pow_nonneg hm n),←Real.rpow_natCast_mul hm,
    mul_comm (n:ℝ) u,Real.rpow_mul_natCast hm]
end MultiplicativeConvolutions.BandLpInterpolation
