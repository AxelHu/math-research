import MovingExceptions.KernelChart

/-! Test the transverse ball on the inverse image of a kernel vector.
Here the inverse linear map is the one for the stopped source frame. -/
noncomputable section
namespace MovingExceptions.Strips
open Metric
open scoped RealInnerProductSpace

variable {X Y W E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def perturbation (P : E → X →L[ℝ] Y) (a₀ : E) (C : X ≃L[ℝ] X) (M : ℝ) (a : E) :
    X →L[ℝ] Y :=
  M • (P a - P a₀).comp C.toContinuousLinearMap

def base (P : E → X →L[ℝ] Y) (a₀ : E) (C : X ≃L[ℝ] X) : X →L[ℝ] Y :=
  (P a₀).comp C.toContinuousLinearMap

variable {P : E → X →L[ℝ] Y} {a₀ : E} {C : X ≃L[ℝ] X}
  {T : X →L[ℝ] W} {M K : ℝ}

theorem scalar_test [(base P a₀ C).ker.HasOrthogonalProjection]
    (hT : ∀ x, ‖T x‖ = ‖(base P a₀ C).ker.orthogonalProjection x‖)
    (hM : 0 < M) (hC : ‖C.symm.toContinuousLinearMap‖ ≤ K)
    (θ : Y) (c : W) (z : X) (hz : P a₀ z = 0) (hz' : ‖z‖ ≤ 1)
    (a : E) (hball : T ((perturbation P a₀ C M a).adjoint θ) ∈ closedBall c M⁻¹) :
    |⟪θ,(P a - P a₀) z⟫ - M⁻¹ * ⟪c,T (C.symm z)⟫| ≤ K*(M^2)⁻¹ := by
  have hk : C.symm z ∈ (base P a₀ C).ker := by
    change P a₀ (C (C.symm z)) = 0
    rw [C.apply_symm_apply,hz]
  have hb : ‖C.symm z‖ ≤ K :=
    (C.symm.toContinuousLinearMap.le_opNorm z).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hz').trans hC)
  have h := chart_strip hT (perturbation P a₀ C M a) θ (C.symm z) hk hb hball
  change |⟪θ,M • ((P a - P a₀) (C (C.symm z)))⟫ - _| ≤ _ at h
  rw [C.apply_symm_apply,real_inner_smul_right] at h
  calc
    _ = M⁻¹ * |M*⟪θ,(P a - P a₀) z⟫ - ⟪c,T (C.symm z)⟫| := by
      rw [← abs_of_pos (inv_pos.mpr hM),← abs_mul]
      rw [abs_of_pos (inv_pos.mpr hM),mul_sub,inv_mul_cancel_left₀ hM.ne']
    _ ≤ M⁻¹ * (M⁻¹*K) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← inv_pow]; ring

end MovingExceptions.Strips
