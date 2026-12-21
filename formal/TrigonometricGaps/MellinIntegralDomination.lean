import TrigonometricGaps.MellinIntegralBeta
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the single-pole integral away from the negative ray

An explicit lower bound for the moving denominator gives integrability by
comparison with the positive real parameter one. On a smaller ball the
derivative is dominated by a constant times the original integrand's norm.
-/

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace TrigonometricGaps.Mellin

variable {a b : ℂ} {w δ : ℝ}

private theorem away_from_pole (ha : a ∈ Complex.slitPlane) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, δ ≤ ‖(exp u : ℂ) + a‖ := by
  rcases Complex.mem_slitPlane_iff.mp ha with hre | him
  · refine ⟨a.re, hre, fun u => le_trans ?_ (Complex.re_le_norm _)⟩
    rw [Complex.add_re, Complex.ofReal_re]
    exact le_add_of_nonneg_left (exp_pos u).le
  · refine ⟨|a.im|, abs_pos.mpr him, fun u => ?_⟩
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using
      Complex.abs_im_le_norm ((exp u : ℂ) + a)

private theorem compare_one (hδ : 0 < δ) (u : ℝ) (hu : δ ≤ ‖(exp u : ℂ) + a‖) :
    ‖kernel w a u‖ ≤ (1 + ‖a - 1‖ / δ) * ‖kernel w 1 u‖ := by
  have ha : 0 < ‖(exp u : ℂ) + a‖ := hδ.trans_le hu
  have hone : 0 < ‖(exp u : ℂ) + 1‖ := by
    apply lt_of_lt_of_le _ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re, Complex.one_re]
    positivity
  have hcomp : ‖(exp u : ℂ) + 1‖ ≤ (1 + ‖a - 1‖ / δ) * ‖(exp u : ℂ) + a‖ := by
    have h := norm_le_norm_add_norm_sub ((exp u : ℂ) + a) ((exp u : ℂ) + 1)
    rw [add_sub_add_left_eq_sub] at h
    rw [add_mul, one_mul]
    refine h.trans (add_le_add_right ?_ _)
    exact (div_mul_cancel₀ ‖a - 1‖ hδ.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  simp only [kernel, norm_div]
  rw [← mul_div_assoc, div_le_div_iff₀ ha hone, mul_comm (1 + ‖a - 1‖ / δ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hcomp (norm_nonneg _)

private theorem kernel_measurable (w : ℝ) (a : ℂ) :
    AEStronglyMeasurable (kernel w a) volume := by
  apply Measurable.aestronglyMeasurable
  unfold kernel
  fun_prop

/-- Integrability for every parameter outside the nonpositive real axis. -/
theorem kernel_integrable (hw : 0 < w) (hw' : w < 1) (ha : a ∈ Complex.slitPlane) :
    Integrable (kernel w a) := by
  obtain ⟨δ, hδ, h⟩ := away_from_pole ha
  refine ((kernel_one_integrable hw hw').norm.const_mul (1 + ‖a - 1‖ / δ)).mono'
    (kernel_measurable w a) ?_
  exact ae_of_all _ fun u => compare_one hδ u (h u)

private def slope (w : ℝ) (b : ℂ) (u : ℝ) : ℂ :=
  -(exp (w * u) : ℂ) / ((exp u : ℂ) + b) ^ 2

private theorem in_ball (u : ℝ) (hδ : 0 < δ) (hu : δ ≤ ‖(exp u : ℂ) + a‖)
    (hb : b ∈ Metric.ball a (δ / 2)) :
    0 < ‖(exp u : ℂ) + b‖ ∧ ‖(exp u : ℂ) + a‖ ≤ 2 * ‖(exp u : ℂ) + b‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hb
  have h := norm_le_norm_add_norm_sub ((exp u : ℂ) + b) ((exp u : ℂ) + a)
  rw [add_sub_add_left_eq_sub] at h
  constructor <;> linarith only [h, hu, hb, hδ]

private theorem slope_bound (u : ℝ) (hδ : 0 < δ) (hu : δ ≤ ‖(exp u : ℂ) + a‖)
    (hb : b ∈ Metric.ball a (δ / 2)) :
    ‖slope w b u‖ ≤ 4 / δ * ‖kernel w a u‖ := by
  obtain ⟨hbpos, hcomp⟩ := in_ball u hδ hu hb
  have ha := hδ.trans_le hu
  have hprod : δ * ‖(exp u : ℂ) + a‖ ≤ 4 * ‖(exp u : ℂ) + b‖ ^ 2 := by
    refine (mul_le_mul (hu.trans hcomp) hcomp ha.le (by positivity)).trans_eq ?_
    ring
  simp only [slope, kernel, norm_div, norm_neg, norm_pow]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (4 : ℝ) ‖(exp (w * u) : ℂ)‖, mul_assoc]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

/-- Holomorphic dependence on the pole parameter. -/
theorem differentiable_kernel_integral (hw : 0 < w) (hw' : w < 1) :
    DifferentiableOn ℂ (fun a => ∫ u, kernel w a u) Complex.slitPlane := by
  intro a ha
  obtain ⟨δ, hδ, h⟩ := away_from_pole ha
  have hmeas : ∀ᶠ b in 𝓝 a, AEStronglyMeasurable (kernel w b) volume :=
    Eventually.of_forall (kernel_measurable w)
  have hslope : AEStronglyMeasurable (slope w a) volume := by
    apply Measurable.aestronglyMeasurable
    unfold slope
    fun_prop
  have hbound : ∀ᵐ u : ℝ, ∀ b ∈ Metric.ball a (δ / 2),
      ‖slope w b u‖ ≤ 4 / δ * ‖kernel w a u‖ :=
    ae_of_all _ fun u _ hb => slope_bound u hδ (h u) hb
  have hderiv : ∀ᵐ u : ℝ, ∀ b ∈ Metric.ball a (δ / 2),
      HasDerivAt (fun z => kernel w z u) (slope w b u) b := by
    filter_upwards with u
    intro b hb
    have hne := norm_pos_iff.mp (in_ball u hδ (h u) hb).1
    simpa only [kernel, slope, Pi.div_def, zero_mul, zero_sub, mul_one] using
      (hasDerivAt_const b (exp (w * u) : ℂ)).div
        ((hasDerivAt_id' b).const_add (exp u : ℂ)) hne
  have hi := kernel_integrable hw hw' ha
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds a (half_pos hδ)) hmeas hi hslope hbound
    (hi.norm.const_mul (4 / δ)) hderiv
  exact hd.2.differentiableAt.differentiableWithinAt

end TrigonometricGaps.Mellin
