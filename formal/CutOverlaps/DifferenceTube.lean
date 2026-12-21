import CutOverlaps.SiteDomains
import Mathlib.Analysis.Complex.Schwarz

/-! Finite interpolation on a shrinking image, by successive
divided differences. The Schwarz estimate handles coinciding
points and avoids choosing paths in the compact core. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Interpolate

variable {X : Type*} {V : X → ℂ} {f : ℂ → ℂ} {R M : ℝ}

structure Tube (V : X → ℂ) (f : ℂ → ℂ) (R M : ℝ) : Prop where
  analytic : ∀ x, DifferentiableOn ℂ f (ball (V x) R)
  bounded : ∀ x, ∀ y ∈ ball (V x) R, ‖f y‖ ≤ M

theorem Tube.center (h : Tube V f R M) (pos : 0 < R) (x : X) : ‖f (V x)‖ ≤ M :=
  h.bounded x _ (mem_ball_self pos)

theorem Tube.slope (h : Tube V f R M) (pos : 0 < R) (x : X) {y : ℂ}
    (near : y ∈ ball (V x) R) : ‖dslope f (V x) y‖ ≤ 2*M/R := by
  refine Complex.norm_dslope_le_div_of_mapsTo_ball (h.analytic x) ?_ near
  intro z hz
  apply mem_closedBall.mpr
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bounded x _ hz) (h.center pos x))

theorem Tube.difference (h : Tube V f R M) (pos : 0 < R)
    (short : ∀ x y, dist (V x) (V y) < R/2) (a : X) :
    Tube V (dslope f (V a)) (R/2) (2*M/R) := by
  have inside (x : X) : ball (V x) (R/2) ⊆ ball (V a) R := by
    intro y hy
    apply mem_ball.mpr
    refine (dist_triangle y (V x) (V a)).trans_lt ?_
    exact (add_lt_add (mem_ball.mp hy) (short x a)).trans_eq (add_halves _)
  refine ⟨?_,fun x _ hz => h.slope pos a (inside x hz)⟩
  intro x
  exact ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds
    (mem_ball_self pos))).mpr (h.analytic a)).mono (inside x)

end CutOverlaps.Interpolate
