import SemigroupLimits.AnalyticPart
import SemigroupLimits.GapDensity

/-!
# The upper half of the dual estimate

The proof is independent of any summability or arithmetic hypothesis on
the spectrum. The quadratic majorant below is integral Cauchy--Schwarz
applied to a bounded perturbation of Haar measure.
-/

namespace SemigroupLimits

noncomputable section
open Set MeasureTheory

theorem GapDensity.norm_sub_one {B : ℤ} {f : Wave} (hf : GapDensity B f)
    (x : Point) : ‖(f - 1) x‖ ≤ 1/2 := by
  obtain ⟨y, h₁, h₂, h⟩ := hf.bounds x
  rw [ContinuousMap.sub_apply, ContinuousMap.one_apply, h, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem GapDensity.low {B : ℤ} {f D : Wave} (hf : GapDensity B f)
    (hD : Modes (Icc (-B) B) D) : avg (D*(f-1)) = 0 := by
  induction hD with
  | zero => rw [zero_mul, avg_zero]
  | add _ _ h₁ h₂ => rw [add_mul, avg_add, h₁, h₂, zero_add]
  | @mode j hj _ =>
    rw [smul_mul_assoc, avg_smul]
    by_cases h : j = 0
    · rw [h, char_zero, one_mul, avg_sub, hf.normalized, avg_one, sub_self, mul_zero]
    · have hgap := hf.gap (-j) (neg_ne_zero.mpr h) (by rwa [abs_neg, abs_le])
      rw [coeff_eq, neg_neg] at hgap
      rw [mul_sub, mul_one, avg_sub, hgap, avg_fourier, if_neg h, sub_self, mul_zero]

theorem dual_upper {B : ℤ} {f D : Wave} (hf : GapDensity B f)
    (hD : Modes (Icc (-B) B) D) (W : Wave) :
    4 * ‖avg ((W+D)*f) - avg (W+D)‖^2 ≤ energy W := by
  rw [← avg_sub, ← mul_sub_one, add_mul, avg_add, hf.low hD, add_zero]
  let G := W * (f-1)
  let t := ‖avg G‖
  have ht : 0 ≤ t := norm_nonneg _
  have hpoint : ∀ x, 8 * t * ‖G x‖ ≤ ‖W x‖^2 + 4*t^2 := by
    intro x
    have hw : ‖G x‖ ≤ ‖W x‖ * (1/2) := by
      rw [show G = _ * _ from rfl, ContinuousMap.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left (hf.norm_sub_one x) (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hw ht, sq_nonneg (‖W x‖ - 2*t)]
  have hbound : 8 * t * t ≤ energy W + 4*t^2 := by
    have h : t ≤ ∫ x, ‖G x‖ ∂haar := norm_integral_le_integral_norm _
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← integral_const_mul, energy]
    have h₁ := real_integrable (W.continuous.norm.pow 2)
    have h₂ : Integrable (fun _ : Point => 4*t^2) haar := integrable_const _
    have hm := integral_mono ((wave_integrable G).norm.const_mul (8*t))
      (h₁.add h₂) hpoint
    simp only [Pi.add_apply] at hm
    rw [integral_add h₁ h₂] at hm
    simpa using hm
  change 4 * t^2 ≤ _
  linarith

end
end SemigroupLimits
