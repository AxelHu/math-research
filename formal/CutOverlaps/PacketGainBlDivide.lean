import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Removing one zero from the inner disk increases the value
at a witness by a factor of at least two, without increasing
the supremum bound on the outer disk. -/

noncomputable section
open Set Metric Complex InnerProductSpace
namespace DistinctPressure.PacketGain.Localization

variable {c z y w : ℂ} {r R A B : ℝ} {f : ℂ → ℂ}


structure Bounded (f : ℂ → ℂ) (c : ℂ) (r A : ℝ) : Prop where
  smooth : DifferentiableOn ℂ f (closedBall c (16*r))
  bound : ∀ z ∈ closedBall c (16*r), ‖f z‖ ≤ A

def remove (r : ℝ) (z : ℂ) (f : ℂ → ℂ) (w : ℂ) :=
  ((10*r:ℝ) : ℂ) * dslope f z w

theorem equation (hz : f z = 0) (w : ℂ) :
    dist w z * ‖remove r z f w‖ = |10*r| * ‖f w‖ := by
  have eq : (w-z)*dslope f z w = f w := by
    simpa [smul_eq_mul,hz] using sub_smul_dslope f z w
  have norm := congrArg norm eq
  rw [norm_mul] at norm
  rw [dist_eq_norm,remove,norm_mul,Complex.norm_real,Real.norm_eq_abs,←norm]
  ring

theorem gain (hr : 0 < r) (h : dist z c ≤ 4*r) (hz : f z = 0) (hw : dist w c ≤ r) :
    2*‖f w‖ ≤ ‖remove r z f w‖ := by
  have le : dist w z ≤ 5*r := by linarith only [dist_triangle_right w z c,h,hw]
  have eq := equation (r := r) hz w
  rw [abs_of_pos (by positivity)] at eq
  apply le_of_mul_le_mul_left _ (show 0 < 5*r by positivity)
  linarith only [eq,mul_le_mul_of_nonneg_right le (norm_nonneg (remove r z f w))]

theorem Bounded.remove_zero (bounded : Bounded f c r A)
    (hr : 0 < r) (h : dist z c ≤ 4*r) (hz : f z = 0) :
    Bounded (remove r z f) c r A := by
  have size : 0 < 16*r := by positivity
  have inner : closedBall c (16*r) ∈ nhds z :=
    closedBall_mem_nhds_of_mem (show z ∈ ball c (16*r) from
      mem_ball.mpr (by linarith only [h,hr]))
  have smooth : DifferentiableOn ℂ (remove r z f) (closedBall c (16*r)) :=
    ((Complex.differentiableOn_dslope inner).mpr bounded.smooth).const_mul _
  refine ⟨smooth,?_⟩
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (smooth.diffContOnCl_ball subset_rfl) _ (by rwa [closure_ball c size.ne'])
  intro y hy
  have on := mem_sphere.mp (frontier_ball_subset_sphere hy)
  have le : 10*r ≤ dist y z := by linarith only [on,dist_triangle y z c,h,hr]
  have eq := equation (r := r) hz y
  rw [abs_of_pos (by positivity)] at eq
  apply le_of_mul_le_mul_left _ (show 0 < 10*r by positivity)
  exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
    (eq.le.trans (mul_le_mul_of_nonneg_left (bounded.bound y (mem_closedBall.mpr on.le))
      (by positivity)))

end DistinctPressure.PacketGain.Localization
