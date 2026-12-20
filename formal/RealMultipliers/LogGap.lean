import RealMultipliers.Relative
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Branch-free logarithmic error. Each comparison supplies a logarithm of
its own ratio. No global logarithm on the domain is required. -/
noncomputable section
open Filter Set Topology Metric

namespace RealMultipliers

def LogGap (z w : ℂ) (r : ℝ) : Prop :=
  ∃ t : ℂ, Complex.exp t * w = z ∧ ‖t‖ ≤ r

namespace LogGap
variable {x y z w : ℂ} {r s : ℝ}

theorem refl (x : ℂ) : LogGap x x 0 := ⟨0, by simp, by simp⟩

theorem mono (h : LogGap x y r) (hrs : r ≤ s) : LogGap x y s := by
  obtain ⟨t, he, ht⟩ := h
  exact ⟨t, he, ht.trans hrs⟩

theorem symm (h : LogGap x y r) : LogGap y x r := by
  obtain ⟨t, rfl, ht⟩ := h
  exact ⟨-t, by rw [Complex.exp_neg, inv_mul_cancel_left₀ (Complex.exp_ne_zero t)],
    by simpa using ht⟩

theorem trans (h : LogGap x y r) (g : LogGap y z s) : LogGap x z (r+s) := by
  obtain ⟨t, rfl, ht⟩ := h
  obtain ⟨u, rfl, hu⟩ := g
  exact ⟨t+u, by rw [Complex.exp_add, mul_assoc], (norm_add_le _ _).trans (add_le_add ht hu)⟩

theorem mul (h : LogGap x y r) (g : LogGap z w s) : LogGap (x*z) (y*w) (r+s) := by
  obtain ⟨t, rfl, ht⟩ := h
  obtain ⟨u, rfl, hu⟩ := g
  exact ⟨t+u, by rw [Complex.exp_add]; ring, (norm_add_le _ _).trans (add_le_add ht hu)⟩

theorem cancel (h : LogGap x y r) (hy : y ≠ 0) : LogGap (x/y) 1 r := by
  obtain ⟨t, rfl, ht⟩ := h
  exact ⟨t, by rw [mul_one, mul_div_cancel_right₀ _ hy], ht⟩

theorem divide (h : LogGap x y r) (g : LogGap z w s) :
    LogGap (x/z) (y/w) (r+s) := by
  obtain ⟨t, rfl, ht⟩ := h
  obtain ⟨u, rfl, hu⟩ := g
  exact ⟨t-u, by rw [Complex.exp_sub, mul_div_mul_comm],
    (norm_sub_le _ _).trans (add_le_add ht hu)⟩

theorem log_norm (h : LogGap x y r) (hy : y ≠ 0) :
    |Real.log ‖x‖ - Real.log ‖y‖| ≤ r := by
  obtain ⟨t, rfl, ht⟩ := h
  rw [norm_mul, Complex.norm_exp, Real.log_mul (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr hy), Real.log_exp, add_sub_cancel_right]
  exact (Complex.abs_re_le_norm t).trans ht

theorem local_bound : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, ‖z - 1‖ ≤ δ →
    ‖Complex.log z‖ ≤ 2 * ‖z - 1‖ := by
  have hc := continuousAt_dslope_same.mpr
    (Complex.differentiableAt_log Complex.one_mem_slitPlane)
  have ht : ‖dslope Complex.log 1 1‖ < 2 := by
    rw [dslope_same, (Complex.hasDerivAt_log Complex.one_mem_slitPlane).deriv, inv_one, norm_one]
    norm_num
  obtain ⟨δ, hδ, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.norm.eventually (gt_mem_nhds ht))
  refine ⟨δ, hδ, fun z hz => ?_⟩
  have h : ‖dslope Complex.log 1 z‖ < 2 := he (mem_closedBall_iff_norm.mpr hz)
  have ee : (z - 1) * dslope Complex.log 1 z = Complex.log z := by
    simpa using sub_smul_dslope Complex.log 1 z
  rw [← ee, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)

end LogGap
end RealMultipliers
