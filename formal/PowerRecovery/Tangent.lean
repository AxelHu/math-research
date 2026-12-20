import PowerRecovery.Mixtures
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! An integrated tangent inequality at error 1/52 will work for
every finite p, including p = 1, without any regularity of the estimator. -/

noncomputable section
namespace PowerRecovery

variable {p w : ℝ}

theorem tangent (hp : 1 ≤ p) (hw : 0 ≤ w) (hw' : w ≤ 1) (u : ℝ) :
    w * (1 + p * (52*u - 1)) ≤ (52 : ℝ)^p * |u|^p := by
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ 52 * |u| - 1 by linarith [abs_nonneg u]) hp
  rw [show 1 + (52 * |u| - 1) = 52 * |u| by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 52) (abs_nonneg u)] at h
  have he : 1 + p * (52*u - 1) ≤ 1 + p * (52 * |u| - 1) := by
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self u) (show 0 ≤ p by linarith)]
  exact (mul_le_mul_of_nonneg_left (he.trans h) hw).trans
    (mul_le_of_le_one_left (by positivity) hw')

theorem point_loss (hp : 1 ≤ p) (hw : 0 ≤ w) (hw' : w ≤ 1) (f g a : ℝ) :
    (2 - 2*p)*w + (52*p) * (w*g - w*f) ≤
      (52 : ℝ)^p * (|g-a|^p + |f-a|^p) := by
  have h := tangent hp hw hw' (a-f)
  rw [abs_sub_comm] at h
  linarith only [h, tangent hp hw hw' (g-a)]

end PowerRecovery
