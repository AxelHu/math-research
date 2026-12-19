import ObservedBands.ShiftEnergy.Sample

/-! At frequency M², an affine perturbation of size M⁻² has
bounded displacement and bounded Lipschitz constant. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Metric
open scoped RealInnerProductSpace

variable {V Y X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] {M ρ W R : ℝ}
  {B : X →L[ℝ] (V →L[ℝ] Y)} {y : Y} {x₀ : X} {S : Set X}

def move (M : ℝ) (B : X →L[ℝ] (V →L[ℝ] Y)) (x₀ : X) (y : Y) (x : X) :=
  (M^2)⁻¹ • (B (x-x₀)).adjoint y

theorem move_bound (hm : 0<M) (hB : ‖B‖≤W) (hy : ‖y‖≤ρ*M^2) (z : X) :
    ‖(M^2)⁻¹ • (B z).adjoint y‖ ≤ W*ρ*‖z‖ := by
  have hw := (norm_nonneg B).trans hB
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (M^2)⁻¹*(‖(B z).adjoint‖*‖y‖) :=
      mul_le_mul_of_nonneg_left ((B z).adjoint.le_opNorm _) (by positivity)
    _ ≤ (M^2)⁻¹*(W*‖z‖*(ρ*M^2)) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left (mul_le_mul ((B.le_opNorm z).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) hy (norm_nonneg _) (by positivity))
        (by positivity)
    _ = _ := by field_simp

theorem move_displacement (hm : 0<M) (hρ : 0≤ρ) (hB : ‖B‖≤W) (hy : ‖y‖≤ρ*M^2)
    (hs : ∀ x∈S, ‖x-x₀‖≤R) :
    Displacement S (closedBall (0:V) (W*ρ*R)) (move M B x₀ y) (W*ρ) := by
  have hw := (norm_nonneg B).trans hB
  refine ⟨fun x hx => mem_closedBall_zero_iff.mpr
    ((move_bound hm hB hy (x-x₀)).trans (mul_le_mul_of_nonneg_left (hs x hx)
      (mul_nonneg hw hρ))),?_⟩
  intro x _ z _
  unfold move
  rw [←smul_sub,←ContinuousLinearMap.sub_apply,←map_sub,←map_sub,sub_sub_sub_cancel_right]
  exact move_bound hm hB hy _

theorem joint_map (T : V →L[ℝ] Y) (B : X →L[ℝ] (V →L[ℝ] Y)) (x₀ x : X) (y : Y) :
    (T+(M^2)⁻¹ • B (x-x₀)).adjoint y=T.adjoint y+move M B x₀ y x := by
  rw [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  rfl

end ShiftEnergy
