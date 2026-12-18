import ConditionalPowers.GaussianMajorant
import ConditionalPowers.TargetBand

/-! Exact scale bookkeeping for the Gaussian and the exterior term.
With b=M⁻² the dimension contributes precisely M^d, while a
fixed enlargement of the physical cap leaves its decay ratio fixed. -/
noncomputable section
namespace ConditionalPowers.ScaleConstants

open MeasureTheory Real
open GaussianMajorant TargetBand
open scoped ENNReal NNReal

theorem gaussian_strength_scale {M : ℝ} (hM : 0<M) (d : ℕ) :
    strength ((M^2)⁻¹) d = Real.pi^((d:ℝ)/2)*M^d := by
  rw [strength,div_inv_eq_mul,Real.mul_rpow Real.pi_pos.le (by positivity)]
  congr 1
  rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]
  have h : (2:ℝ)*((d:ℝ)/2) = d := by ring
  simp only [Nat.cast_ofNat]
  rw [h,Real.rpow_natCast]

theorem gaussian_cutoff_scale {M : ℝ} (hM : 0<M) (C : ℝ) :
    Real.exp (((M^2)⁻¹)*((2*C)*M)^2) = Real.exp ((2*C)^2) := by
  congr 1
  rw [mul_pow, ← mul_assoc, mul_comm ((M^2)⁻¹) _, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

theorem gaussian_decay_scale {M : ℝ} (hM : 0<M) (a : ℝ) :
    Real.exp (-Real.pi^2*(a/M)^2/((M^2)⁻¹)) = Real.exp (-Real.pi^2*a^2) := by
  congr 1
  field_simp

theorem source_rate_power {M : ℝ} (hM : 0<M) (η : ℝ) (d : ℕ) :
    strength ((M^2)⁻¹) d * M^(-(d:ℝ)+η) = Real.pi^((d:ℝ)/2) * M^η := by
  rw [gaussian_strength_scale hM d,mul_assoc,← Real.rpow_natCast M d,← Real.rpow_add hM]
  congr 2
  ring

theorem combined_rate_power {M : ℝ} (hM : 0<M) (α η : ℝ) :
    M^η * M^(-α) = M^(η-α) := by rw [← Real.rpow_add hM,sub_eq_add_neg]

theorem exterior_power_rescaling {M C : ℝ} (hM : 0<M) (hC : 0<C) (k : ℕ) :
    ((1+2*C*M)^k)⁻¹ ≤ ((2*C)^k)⁻¹*((M^k)⁻¹) := by
  rw [← mul_inv, ← mul_pow]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact pow_le_pow_left₀ (by positivity) (by linarith) k

end ConditionalPowers.ScaleConstants
