import HolomorphicOverlaps.PlaneSpread

/-!
# Uniform bounds for a holomorphic divided difference

All nodes stay inside the inner disk. The same larger disk may be
reused at every order, by estimating on its boundary.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Topology Filter

structure Buffered (f : ℂ → ℂ) (p : ℂ) (r e B : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (closedBall p (r+e))
  bound : ∀ x ∈ closedBall p (r+e), ‖f x‖ ≤ B

variable {f : ℂ → ℂ} {x y p : ℂ} {r e B : ℝ}

lemma slope_estimate (he : 0 < e) (hx : ‖f x‖ ≤ B) (hy : ‖f y‖ ≤ B)
    (hs : e ≤ ‖y - x‖) : ‖dslope f x y‖ ≤ (2 / e) * B := by
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  calc
    _ ≤ ‖dslope f x y‖ * ‖y - x‖ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    _ = ‖f y - f x‖ := (norm_dslope_pair _ _ _).symm
    _ ≤ 2 * B := by linarith [norm_sub_le (f y) (f x)]

theorem Buffered.slope (h : Buffered f p r e B) (he : 0 < e)
    (hx : x ∈ closedBall p r) : Buffered (dslope f x) p r e ((2 / e) * B) := by
  have hx' := mem_closedBall.mp hx
  have hr := (dist_nonneg (x := x) (y := p)).trans hx'
  have hi : x ∈ ball p (r+e) := mem_ball.mpr (by linarith)
  have hg := (Complex.differentiableOn_dslope
    (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall)).mpr h.diff
  refine ⟨hg, ?_⟩
  intro y hy
  have hc : DifferentiableOn ℂ (dslope f x) (closure (closedBall p (r+e))) := by
    rwa [isClosed_closedBall.closure_eq]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    hc.diffContOnCl ?_ (subset_closure hy)
  intro z hz
  rw [frontier_closedBall _ (by linarith : r+e ≠ 0), mem_sphere] at hz
  refine slope_estimate he (h.bound _ (ball_subset_closedBall hi))
    (h.bound _ (mem_closedBall.mpr hz.le)) ?_
  rw [← dist_eq_norm]
  linarith [dist_triangle z x p]

end HolomorphicOverlaps
