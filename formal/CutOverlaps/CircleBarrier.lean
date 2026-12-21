import CutOverlaps.CircleCost
import Mathlib.Analysis.Normed.Module.Connected

/-! A missed modulus on a circle and one reference point
on the small side control the entire closed disk. -/

noncomputable section
open Metric
namespace CutOverlaps.Barrier

variable {x y a : ℂ} {R M : ℝ} {f : ℂ → ℂ}

theorem barrier (pr : 0 < R) (hy : y ∈ ball a R)
    (diff : DifferentiableOn ℂ f (closedBall a R))
    (hx : x ∈ sphere a R) (small : ‖f x‖ < M)
    (missed : ∀ z ∈ sphere a R, ‖f z‖ ≠ M) : ‖f y‖ ≤ M := by
  have conn : IsPreconnected (sphere a R) := isPreconnected_sphere (by simp) a R
  have cont : ContinuousOn (fun z => ‖f z‖) (sphere a R) :=
    (diff.continuousOn.mono sphere_subset_closedBall).norm
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (diff.diffContOnCl_ball (Set.Subset.refl _)) ?_ (subset_closure hy)
  rw [frontier_ball _ pr.ne']
  intro z hz
  by_contra! large
  obtain ⟨w,hw,eq⟩ := conn.intermediate_value hx hz cont
    (show M ∈ Set.Icc ‖f x‖ ‖f z‖ from ⟨small.le,large.le⟩)
  exact missed w hw eq

end CutOverlaps.Barrier
