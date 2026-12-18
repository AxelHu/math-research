import ConditionalPowers.BandModes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The parameter Fourier expansion is passed through the averaging
over actual stopped-prefix laws under its uniform summable envelope. -/
noncomputable section
namespace ConditionalPowers.IntegrateParameterModes
open MeasureTheory Set
variable {X I : Type*} [MeasurableSpace X] [Countable I]

/-- Integrating the actual pointwise modal series against a finite
prefix measure, after the unit-modulus interior phase is applied,
gives the sum of the true mode integrals. -/
theorem integrate_modes (μ : Measure X) [IsFiniteMeasure μ]
    (f p : X→ℂ) (hp : Measurable p) (hP : ∀ x, ‖p x‖≤1)
    (A : I→X→ℂ) (hA : ∀ j, Measurable (A j))
    (B : I→ℝ) (hS : Summable B)
    (hBound : ∀ j x, ‖A j x‖≤B j)
    (hsum : ∀ x, HasSum (fun j => A j x) (f x)) :
    HasSum (fun j => ∫ x, p x*A j x ∂μ) (∫ x,p x*f x ∂μ) := by
  let F (j : I) (x : X) := p x*A j x
  have hFb (j : I) (x : X) : ‖F j x‖≤B j := by
    rw [show F j x=p x*A j x by rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hP x)).trans (hBound j x)
  have hI (j : I) : Integrable (F j) μ :=
    Integrable.of_bound (hp.mul (hA j)).aestronglyMeasurable (B j)
      (Filter.Eventually.of_forall (hFb j))
  have hI' (j : I) : (∫ x,‖F j x‖ ∂μ)≤μ.real univ*B j :=
    (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall (hFb j))).trans_eq
      (by rw [integral_const,smul_eq_mul,mul_comm])
  have hs (x : X) : HasSum (fun j => F j x) (p x*f x) := (hsum x).mul_left _
  have hsN : Summable (fun j => ∫ x,‖F j x‖ ∂μ) :=
    (hS.mul_left (μ.real univ)).of_norm_bounded fun j => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hI' j
  have he : (∫ x,p x*f x ∂μ) = ∫ x,∑' j,F j x ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => (hs x).tsum_eq.symm)
  rw [he]
  exact hasSum_integral_of_summable_integral_norm hI hsN

end ConditionalPowers.IntegrateParameterModes
