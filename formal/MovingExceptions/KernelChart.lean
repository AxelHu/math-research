import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Transfer a ball condition through a chart known only by its norm
identity. In particular no chosen inverse of an orthonormal frame is
needed, even if the centre is outside the range of the chart. -/
noncomputable section
namespace MovingExceptions.Strips
open Metric
open scoped RealInnerProductSpace
variable {X Y W : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {J : Submodule ℝ X} [J.HasOrthogonalProjection] {T : X →L[ℝ] W}

theorem inner_chart (hT : ∀ x, ‖T x‖ = ‖J.orthogonalProjection x‖)
    (x z : X) (hz : z ∈ J) : ⟪T x,T z⟫ = ⟪x,z⟫ := by
  have h := hT (x+z)
  rw [map_add,map_add] at h
  have heq : ⟪T x,T z⟫ = ⟪J.orthogonalProjection x,J.orthogonalProjection z⟫ := by
    have hn := norm_add_sq_real (T x) (T z)
    rw [h,hT x,hT z,norm_add_sq_real] at hn
    linarith
  let v : J := ⟨z,hz⟩
  rw [heq,show J.orthogonalProjection z = v from
    Submodule.orthogonalProjection_mem_subspace_eq_self v]
  exact Submodule.inner_orthogonalProjection_eq_of_mem_right v x

theorem norm_chart (hT : ∀ x, ‖T x‖ = ‖J.orthogonalProjection x‖)
    (z : X) (hz : z ∈ J) : ‖T z‖ = ‖z‖ := by
  let v : J := ⟨z,hz⟩
  rw [hT,show J.orthogonalProjection z = v from
    Submodule.orthogonalProjection_mem_subspace_eq_self v]
  rfl

/-- A ball about an arbitrary point of W supplies a scalar strip for
every bounded vector in the kernel. -/
theorem chart_strip [CompleteSpace X] [CompleteSpace Y]
    (hT : ∀ x, ‖T x‖ = ‖J.orthogonalProjection x‖)
    (U : X →L[ℝ] Y) (θ : Y) (z : X) (hz : z ∈ J) {L r : ℝ} (hl : ‖z‖ ≤ L)
    {c : W} (hu : T (U.adjoint θ) ∈ closedBall c r) :
    |⟪θ,U z⟫ - ⟪c,T z⟫| ≤ r * L := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← inner_chart hT _ z hz,← inner_sub_left]
  apply (abs_real_inner_le_norm _ _).trans
  rw [mem_closedBall,dist_eq_norm_sub] at hu
  exact mul_le_mul hu ((norm_chart hT _ hz).trans_le hl) (norm_nonneg _)
    ((norm_nonneg _).trans hu)

/-- Apply the adjoint to the centre, then project onto J. The radius is unchanged and the projected centre depends
on neither the law nor the radius. -/
theorem pullback_ball [CompleteSpace X] [CompleteSpace W]
    (hT : ∀ x, ‖T x‖ = ‖J.orthogonalProjection x‖) (c : W) :
    ∃ y : J, ∀ r : ℝ, T ⁻¹' closedBall c r ⊆ J.orthogonalProjection ⁻¹' closedBall y r := by
  have hA : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro x
    rw [one_mul,hT]
    exact J.norm_orthogonalProjection_apply_le x
  have hb : ‖T.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hA
  have heq (x : X) : J.orthogonalProjection (T.adjoint (T x)) = J.orthogonalProjection x := by
    apply ext_inner_right ℝ
    intro v
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_right,
      Submodule.inner_orthogonalProjection_eq_of_mem_right,ContinuousLinearMap.adjoint_inner_left]
    exact inner_chart hT x v v.property
  refine ⟨J.orthogonalProjection (T.adjoint c),fun r x hx => ?_⟩
  have hy : ‖T x - c‖ ≤ r := (dist_eq_norm_sub (T x) c).symm.trans_le (mem_closedBall.mp hx)
  have hh : ‖T.adjoint (T x - c)‖ ≤ r :=
    (T.adjoint.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans hy)
  have hb' := (J.norm_orthogonalProjection_apply_le (T.adjoint (T x - c))).trans hh
  rw [map_sub,map_sub,heq] at hb'
  exact mem_closedBall.mpr ((dist_eq_norm_sub (J.orthogonalProjection x)
    (J.orthogonalProjection (T.adjoint c))).trans_le hb')

end MovingExceptions.Strips
