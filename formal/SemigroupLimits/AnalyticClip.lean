import SemigroupLimits.AnalyticPart
import SemigroupLimits.AnalyticWave
import Mathlib.Tactic.Positivity

/-!
# A bounded analytic clip retaining a large pairing

The argument controls pairing loss directly instead of estimating the
norm of the error first. We use |exp z - 1| ≤ 2 |z| for Re z ≤ 0.
-/

namespace SemigroupLimits

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

theorem exp_loss (z : ℂ) (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  rcases le_total ‖z‖ 1 with h | h
  · exact Complex.norm_exp_sub_one_le h
  · have ht := norm_sub_le (Complex.exp z) 1
    rw [Complex.norm_exp, norm_one] at ht
    linarith [Real.exp_le_one_iff.mpr hz]

def exponent (H : Wave) (R : ℝ) : Wave := ((-((R ^ 2)⁻¹) : ℝ) : ℂ) • H

theorem exponent_re {R : ℝ} {H W : Wave} {x : Point} (hx : (H x).re = ‖W x‖^2) :
    (exponent H R x).re = -(‖W x‖ / R)^2 := by
  rw [exponent, ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, hx, div_pow, div_eq_mul_inv]
  ring

theorem exponent_norm {R : ℝ} (hR : 0 < R) (H : Wave) (x : Point) :
    R^2 * ‖exponent H R x‖ = ‖H x‖ := by
  rw [exponent, ContinuousMap.smul_apply, norm_smul, Complex.norm_real,
    norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (R ^ 2)⁻¹),
    ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem clip_bound {R : ℝ} (hR : 0 < R) {H W : Wave} {x : Point}
    (hx : (H x).re = ‖W x‖^2) :
    ‖(W * NormedSpace.exp (exponent H R)) x‖ ≤ R := by
  rw [ContinuousMap.mul_apply, norm_mul, exp_apply, Complex.norm_exp, exponent_re hx,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm R,
    ← div_le_iff₀ hR]
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith [sq_nonneg (‖W x‖/R - 1)]

theorem clip_point_loss {R : ℝ} (hR : 0 < R) {H W : Wave} {x : Point}
    (hx : (H x).re = ‖W x‖^2) :
    R^2 * ‖(W * NormedSpace.exp (exponent H R) * star W - W * star W) x‖
    ≤ 2 * ‖H x‖^2 := by
  let z := exponent H R x
  have hz : z.re ≤ 0 := by
    rw [show z = exponent H R x from rfl, exponent_re hx]
    exact neg_nonpos.mpr (sq_nonneg _)
  have hnorm := exponent_norm hR H x
  have hsq : ‖W x‖ ^ 2 ≤ ‖H x‖ := hx ▸ Complex.re_le_norm _
  rw [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.mul_apply,
    ContinuousMap.mul_apply, exp_apply, ← sub_mul, ← mul_sub_one,
    norm_mul, norm_mul, ContinuousMap.star_apply, norm_star]
  calc
    _ = R^2 * ‖W x‖^2 * ‖Complex.exp z - 1‖ := by dsimp [z]; ring
    _ ≤ R^2 * ‖W x‖^2 * (2 * ‖z‖) :=
      mul_le_mul_of_nonneg_left (exp_loss z hz) (by positivity)
    _ = 2 * ‖W x‖^2 * ‖H x‖ := by
      rw [show 2 * ‖W x‖ ^ 2 * ‖H x‖ = 2 * ‖W x‖ ^ 2 * (R^2 * ‖z‖)
          from congrArg (2 * ‖W x‖ ^ 2 * ·) hnorm.symm]
      ring
    _ ≤ 2 * ‖H x‖^2 := by nlinarith [mul_le_mul_of_nonneg_right hsq (norm_nonneg (H x))]

theorem clip_pair_loss {R : ℝ} (hR : 0 < R) {H W : Wave}
    (hx : ∀ x, (H x).re = ‖W x‖^2) :
    R^2 * ‖avg (W * NormedSpace.exp (exponent H R) * star W) - (energy W : ℂ)‖
    ≤ 2 * energy H := by
  let G := W * NormedSpace.exp (exponent H R) * star W - W * star W
  have h : avg G = avg (W * NormedSpace.exp (exponent H R) * star W) - (energy W : ℂ) := by
    rw [show G = _ - _ from rfl, avg_sub, normSq_mean, energy]
  rw [← h, avg, energy, ← integral_const_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm G) (sq_nonneg R))
  rw [← integral_const_mul]
  exact integral_mono ((wave_integrable G).norm.const_mul _)
    ((real_integrable (H.continuous.norm.pow 2)).const_mul _)
    (fun x => clip_point_loss hR (hx x))

theorem Modes.bounded_clip {B : ℤ} {W : Wave} (hW : Modes (Ioi B) W)
    {R : ℝ} (hR : 0 < R) (h4 : 8 * fourth W ≤ R^2 * energy W) :
    ∃ F, AnalyticWave F ∧ Above B F ∧ (∀ x, ‖F x‖ ≤ R) ∧ energy W ≤ 2 * ‖avg (W * star F)‖ := by
  obtain ⟨H, hH, hx, h2⟩ := hW.analyticSquare
  let F := W * NormedSpace.exp (exponent H R)
  refine ⟨F, hW.analytic.mul (hH.analytic.smul _).exp,
    hW.above_mul_exp (hH.smul _), fun x => clip_bound hR (hx x), ?_⟩
  have hcost := clip_pair_loss hR hx
  have he : R^2 * ‖avg (F * star W) - (energy W : ℂ)‖ ≤ R^2 * energy W / 2 := by
    apply hcost.trans
    linarith
  have hnorm : ‖avg (F * star W) - (energy W : ℂ)‖ ≤ energy W / 2 := by
    rw [mul_div_assoc] at he
    exact le_of_mul_le_mul_left he (by positivity)
  have htriangle := norm_le_norm_sub_add (energy W : ℂ) (avg (F * star W))
  rw [Complex.norm_real, Real.norm_of_nonneg (energy_nonneg _), norm_sub_rev] at htriangle
  have heq : ‖avg (W * star F)‖ = ‖avg (F * star W)‖ := by
    rw [show W * star F = star (F * star W) by rw [star_mul F, star_star],
      avg_star, Complex.norm_conj]
  rw [heq]
  linarith

end
end SemigroupLimits
