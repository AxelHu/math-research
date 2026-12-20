import AnalyticOverlaps.FieldPrefix

/-!
# Building the binary auxiliary system

All derivative and separation constants for the short blocks come
from the original branches and the lower Lipschitz constant.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω : Set ℂ} {r R a d κ : ℝ} {i j : ι}

theorem blocks_of_bounds {B : Bool → ℂ → ℂ} {σ : ℝ}
    (ho : IsOpen Ω) (hB : ∀ b, Branch Ω (B b))
    (hl : ∀ b, LowerOn Ω (B b) σ) (hp : 0 < σ) (hr : 0 < r)
    (hs : closedBall (0 : ℂ) (2 * r) ⊆ Ω)
    (hu : ∀ b, ∀ z ∈ closedBall (0 : ℂ) (2 * r),
      ‖B b z‖ ≤ r ∧ ‖deriv (B b) z‖ ≤ 1 / 2) :
    ∃ D, Blocks B (ball 0 (2 * r)) σ (1 / 2) D := by
  have hsub : ball (0 : ℂ) (2 * r) ⊆ Ω := ball_subset_closedBall.trans hs
  have hbound (b : Bool) (z : ℂ) (hz : z ∈ ball 0 (2 * r)) :
      σ ≤ ‖deriv (B b) z‖ ∧ ‖deriv (B b) z‖ ≤ 1 / 2 := by
    exact ⟨(hl b).slope_bound ho (hsub hz) ((hB b).analytic _ (hsub hz)).differentiableAt,
      (hu b z (ball_subset_closedBall hz)).2⟩
  obtain ⟨M, hm, hM⟩ := binary_bound (isCompact_closedBall (0 : ℂ) (2 * r))
    (fun b => deriv (deriv (B b))) (fun b => (hB b).analytic.deriv.deriv.continuousOn.mono hs)
  have hσ := hbound false 0 (mem_ball_self (by positivity))
  refine ⟨2 * M / σ, isOpen_ball, ?_, hp, hσ.1.trans hσ.2, by norm_num,
    by positivity, hbound, ?_⟩
  · intro b
    refine ⟨(hB b).analytic.mono hsub, ?_, fun z hz => (hB b).noncritical z (hsub hz),
      fun x hx => (hB b).real x (hsub hx)⟩
    intro z hz
    exact mem_ball_zero_iff.mpr ((hu b _ (ball_subset_closedBall hz)).1.trans_lt (by linarith))
  · intro b z hz
    apply (hM b z (ball_subset_closedBall hz)).trans
    calc
      M = 2 * M / σ * (1 - 1 / 2) * σ := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbound b z hz).1
        (mul_nonneg (by positivity) (by norm_num))

theorem construct_blocks (ho : IsOpen Ω) (hΩ : Ω ⊆ closedBall 0 R)
    (hφ : ∀ i, Branch Ω (φ i)) (hκ : 0 < κ) (hl : ∀ i, LowerOn Ω (φ i) κ)
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z) (ha : 0 < |a|) (ha' : |a| < 1)
    (hr : 0 < r) (hs : closedBall (0 : ℂ) (2 * r) ⊆ Ω) (hd : 0 < d)
    (hgap : ∀ b c : Bool, b ≠ c → ∀ x ∈ closedBall (0 : ℂ) r,
      ∀ y ∈ closedBall (0 : ℂ) r, d ≤ dist (φ (letter i j b) x) (φ (letter i j c) y)) :
    ∃ (k : ℕ) (D : ℝ),
      Blocks (word φ ∘ twoWords i j k) (ball 0 (2 * r)) (κ ^ (k + 1)) (1 / 2) D ∧
      Separated (word φ ∘ twoWords i j k) (closedBall 0 r) (κ ^ (k + 1)) (|a| ^ k * d) := by
  obtain ⟨k, hu⟩ := choose_prefix ho hΩ hφ hlin ha' hr hs j
  let B := word φ ∘ twoWords i j k
  have hB (b : Bool) : Branch Ω (B b) := branch_word hφ _
  have hL (b : Bool) : LowerOn Ω (B b) (κ ^ (k + 1)) := by
    simpa only [B, Function.comp_apply, twoWords_length] using
      lower_word hφ hκ hl (twoWords i j k b)
  obtain ⟨D, hb⟩ := blocks_of_bounds ho hB hL (by positivity) hr hs hu
  have hh : closedBall (0 : ℂ) r ⊆ closedBall 0 (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨k, D, hb, mem_closedBall_self hr.le, ?_, ?_, ?_, by positivity,
    hb.ordered.trans (by norm_num), by positivity⟩
  · intro b x hx
    exact mem_closedBall_zero_iff.mpr (hu b _ (hh hx)).1
  · intro b x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact hL b _ (hs (hh hx)) _ (hs (hh hy))
  · intro b c hbc x hx y hy
    rw [Function.comp_apply, Function.comp_apply, prefix_gap hφ hlin k b c
      (hs (hh hx)) (hs (hh hy))]
    exact mul_le_mul_of_nonneg_left (hgap b c hbc x hx y hy) (by positivity)

end AnalyticOverlaps.Field
