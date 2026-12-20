import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Relative oscillation in a small complex disk

The bound on the logarithmic derivative is expressed without division.
Taking a maximum before estimating the variation avoids choosing a
branch of the complex logarithm.
-/

noncomputable section
namespace AnalyticOverlaps.Field

open Set Metric

variable {F : ℂ → ℂ} {x : ℂ} {r D ε : ℝ}

/-- A quantitative input on a closed disk, with its center allowed
to vary. The hypotheses permit zeros. -/
structure LogControl (F : ℂ → ℂ) (x : ℂ) (r D : ℝ) : Prop where
  radius : 0 ≤ r
  bound : 0 ≤ D
  analytic : AnalyticOnNhd ℂ F (closedBall x r)
  estimate : ∀ z ∈ closedBall x r, ‖deriv F z‖ ≤ D * ‖F z‖

lemma LogControl.variation (h : LogControl F x r D) (hsmall : 2 * D * r ≤ 1) :
    ∀ z ∈ closedBall x r,
      ‖F z‖ ≤ 2 * ‖F x‖ ∧ ‖F z - F x‖ ≤ 2 * D * r * ‖F x‖ := by
  have hx : x ∈ closedBall x r := mem_closedBall_self h.radius
  obtain ⟨w, hw, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x, hx⟩ h.analytic.continuousOn.norm
  have htop : ∀ z ∈ closedBall x r, ‖F z‖ ≤ ‖F w‖ := fun _ hz => hmax hz
  have hvar (z : ℂ) (hz : z ∈ closedBall x r) :
      ‖F z - F x‖ ≤ D * ‖F w‖ * r := by
    have hmv := (convex_closedBall x r).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (h.analytic y hy).differentiableAt)
      (fun y hy => (h.estimate y hy).trans (mul_le_mul_of_nonneg_left (htop y hy) h.bound))
      hx hz
    exact hmv.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz)
      (mul_nonneg h.bound (norm_nonneg _)))
  have hsup : ‖F w‖ ≤ 2 * ‖F x‖ := by
    have ht := (norm_sub_norm_le (F w) (F x)).trans (hvar w hw)
    have hu := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (F w))
    linarith
  intro z hz
  refine ⟨(htop z hz).trans hsup, (hvar z hz).trans ?_⟩
  calc
    _ ≤ D * (2 * ‖F x‖) * r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup h.bound) h.radius
    _ = _ := by ring

lemma LogControl.relative (h : LogControl F x r D) (hsmall : 2 * D * r ≤ ε)
    (he : ε ≤ 1) (hx : F x ≠ 0) {z : ℂ} (hz : z ∈ closedBall x r) :
    ‖F z / F x - 1‖ ≤ ε := by
  rw [← div_self hx, ← sub_div, norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr
    (((h.variation (hsmall.trans he) z hz).2).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)))

lemma LogControl.derivative (h : LogControl F x r D) (hsmall : 2 * D * r ≤ ε)
    (he : ε ≤ 1) (hbase : ‖F x‖ ≤ r) {z : ℂ} (hz : z ∈ closedBall x r) :
    ‖deriv F z‖ ≤ ε := by
  apply (h.estimate z hz).trans
  have hv := (h.variation (hsmall.trans he) z hz).1
  have hm := mul_le_mul_of_nonneg_left (hv.trans
    (mul_le_mul_of_nonneg_left hbase (by norm_num : (0 : ℝ) ≤ 2))) h.bound
  linarith

end AnalyticOverlaps.Field
