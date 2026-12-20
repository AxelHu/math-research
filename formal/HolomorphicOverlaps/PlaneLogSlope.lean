import HolomorphicOverlaps.PlaneDepth

/-!
# Word distortion without a global summable contraction estimate

The zero-free estimate of AnalyticOverlaps.FieldZeroFree is applied to
the normalized derivative of the entire prefix. A bound proportional to
the zero budget suffices on the shrinking input disk.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric

def logCost (σ C : ℝ) := 1 + |Real.log C| + 2 * |Real.log σ|

def slopeCost (σ C r : ℝ) := 8 * logCost σ C / r

variable {σ C r : ℝ} {N m : ℕ}

lemma logCost_pos (σ C : ℝ) : 0 < logCost σ C := by unfold logCost; positivity

lemma slopeCost_pos (σ C : ℝ) (hr : 0 < r) : 0 < slopeCost σ C r := by
  have := logCost_pos σ C
  unfold slopeCost
  positivity

lemma logCost_control (hs : 0 < σ) (hc : 0 < C) (hn : N ≤ 2 ^ m)
    {v : ℝ} (hl : σ ^ N * σ ^ m ≤ v) :
    -Real.log (v / C) ≤ logCost σ C * 2 ^ m := by
  have hp : 0 < σ ^ N * σ ^ m := by positivity
  have ht := Real.log_le_log hp hl
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at ht
  rw [Real.log_div (hp.trans_le hl).ne' hc.ne']
  have hN : (N : ℝ) ≤ 2 ^ m := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 2 ^ m := by exact_mod_cast m.lt_two_pow_self.le
  have h₁ : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_right hN (abs_nonneg (Real.log σ))
  have h₃ := mul_le_mul_of_nonneg_right hm (abs_nonneg (Real.log σ))
  have h₄ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (Real.log C))
  have h₅ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log σ)) (Nat.cast_nonneg (α := ℝ) N)
  have h₆ := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log σ)) (Nat.cast_nonneg (α := ℝ) m)
  unfold logCost
  linarith [le_abs_self (Real.log C)]

theorem slope_control {F : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < σ) (hc : 0 < C) (hn : N ≤ 2 ^ m)
    (ha : AnalyticOnNhd ℂ F (closedBall 0 (32 * r)))
    (hF : ∀ z ∈ closedBall 0 (32 * r), F z ≠ 0)
    (hu : ∀ z ∈ closedBall 0 (32 * r), ‖F z‖ ≤ C)
    (hl : σ ^ N * σ ^ m ≤ ‖F 0‖) :
    LogControl F 0 (2 * r) (slopeCost σ C r * 2 ^ m) := by
  let g := fun z => F z / (C : ℂ)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 (32 * r)) := ha.div_const
  have hnorm (z : ℂ) : ‖g z‖ = ‖F z‖ / C := by
    unfold g
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have hdeep : ∀ z ∈ ball (0 : ℂ) (7 * r), g z ≠ 0 :=
    fun z hz => div_ne_zero (hF z (ball_subset_closedBall
      (ball_subset_ball (by linarith : 7 * r ≤ 32 * r) hz))) (Complex.ofReal_ne_zero.mpr hc.ne')
  have hbound (z : ℂ) (hz : z ∈ closedBall 0 (32 * r)) : ‖g z‖ ≤ 1 := by
    rw [hnorm, div_le_one hc]
    exact hu _ hz
  have h₀ : -Real.log ‖g 0‖ ≤ logCost σ C * 2 ^ m := by
    rw [hnorm]
    exact logCost_control hs hc hn hl
  have hpos := logCost_pos σ C
  have hcost := slopeCost_pos σ C hr
  refine ⟨by positivity, by positivity, ha.mono (closedBall_subset_closedBall (by linarith)), ?_⟩
  intro z hz
  have hv := zeroFree_disk hr (by positivity : 0 < logCost σ C * 2 ^ m)
    hg.differentiableOn hdeep hbound (by simpa using hr.le : ‖(0 : ℂ)‖ ≤ r) h₀
    (mem_closedBall_zero_iff.mp hz)
  rw [hnorm] at hv
  unfold g at hv
  rw [deriv_div_const, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hc] at hv
  exact hv.trans_eq (by unfold slopeCost; ring)

end HolomorphicOverlaps
