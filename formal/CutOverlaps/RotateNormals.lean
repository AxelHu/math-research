import CutOverlaps.ProjectionTerminal

/-! The stored similarities only assume additivity and a distance
identity. Recover a genuine real orthogonal map and transport each
fixed projection normal through it. -/

noncomputable section
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.RatioMark
open Transfer Packet

variable {K : Type*} [Fintype K] (R : RatioMark K)

theorem continuous : Continuous R.act := by
  have lip : LipschitzWith 1 R.act := LipschitzWith.of_dist_le_mul fun x y => by
    rw [R.metric]
    exact mul_le_mul_of_nonneg_right (by simpa using R.small) dist_nonneg
  exact lip.continuous

def unitaryPart : Space K ≃ₗᵢ[ℝ] Space K :=
  let L : Space K →ₗᵢ[ℝ] Space K := {
    toLinearMap := R.ratio⁻¹ • (R.act.toRealLinearMap R.continuous).toLinearMap
    norm_map' x := by
      change ‖R.ratio⁻¹ • R.act x‖ = ‖x‖
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr R.pos).le,
        Layout.scaled_difference,inv_mul_cancel_left₀ R.pos.ne']
  }
  L.toLinearIsometryEquiv rfl

theorem act_unitary (x : Space K) : R.act x = R.ratio • R.unitaryPart x := by
  change _ = R.ratio • R.ratio⁻¹ • R.act x
  rw [smul_inv_smul₀ R.pos.ne']

theorem rotate_view (u x : Space K) :
    project u (R.unitaryPart x) = R.unitaryPart (project (R.unitaryPart.symm u) x) := by
  obtain ⟨z,rfl⟩ := R.unitaryPart.surjective u
  rw [project,project,LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.inner_map_map,
    map_sub,map_smul]

theorem rotate_scaled (u x : Space K) (a : ℝ) :
    project u (a • R.act x) = a • R.act (project (R.unitaryPart.symm u) x) := by
  have e (b : ℝ) (y : Space K) : project u (b • y) = b • project u y := by
    rw [project,project,real_inner_smul_right,smul_sub,mul_smul]
  rw [R.act_unitary,R.act_unitary (project _ _),e,e,R.rotate_view]

end CutOverlaps.Dictionary.RatioMark

namespace CutOverlaps.Dictionary.Packet
open Transfer

variable {K : Type*} [Fintype K]

theorem project_diff (u x y : Space K) :
    project u x - project u y = project u (x-y) := by
  rw [project,project,project,inner_sub_right,sub_smul]
  abel

theorem project_distance (R : RatioMark K) (x y z w u : Space K) (t : ℕ)
    (eq : z - w = (2:ℝ)^t • R.act (x-y)) :
    dist (project u z) (project u w) =
      (2:ℝ)^t * R.ratio * dist (project (R.unitaryPart.symm u) x)
        (project (R.unitaryPart.symm u) y) := by
  rw [dist_eq_norm,project_diff,eq,R.rotate_scaled,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)^t),Layout.scaled_difference,
    dist_eq_norm,project_diff,mul_assoc]

end CutOverlaps.Dictionary.Packet
