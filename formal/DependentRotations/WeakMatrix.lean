import DependentRotations.WeakCover
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operator distance from an orthogonal representation
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {K E : Type*} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))

def rotationOp (g : K) : E →L[ℝ] E :=
  (ρ g).toContinuousLinearEquiv.toContinuousLinearMap

def rotationDist (g h : K) := ‖rotationOp ρ g - rotationOp ρ h‖

theorem rotation_left_le (x g h : K) :
    rotationDist ρ (x*g) (x*h) ≤ rotationDist ρ g h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  change ‖ρ (x*g) y - ρ (x*h) y‖ ≤ _
  rw [map_mul, map_mul]
  change ‖ρ x (ρ g y) - ρ x (ρ h y)‖ ≤ _
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact (rotationOp ρ g - rotationOp ρ h).le_opNorm y

theorem rotation_right_le (x g h : K) :
    rotationDist ρ (g*x) (h*x) ≤ rotationDist ρ g h := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  have h' := (rotationOp ρ g - rotationOp ρ h).le_opNorm (ρ x y)
  rw [LinearIsometryEquiv.norm_map] at h'
  change ‖ρ (g*x) y - ρ (h*x) y‖ ≤ _
  rw [map_mul, map_mul]
  exact h'

theorem rotation_left (x g h : K) :
    rotationDist ρ (x*g) (x*h) = rotationDist ρ g h := by
  refine le_antisymm (rotation_left_le ρ x g h) ?_
  simpa only [inv_mul_cancel_left] using rotation_left_le ρ x⁻¹ (x*g) (x*h)

theorem rotation_right (x g h : K) :
    rotationDist ρ (g*x) (h*x) = rotationDist ρ g h := by
  refine le_antisymm (rotation_right_le ρ x g h) ?_
  simpa only [mul_inv_cancel_right] using rotation_right_le ρ x⁻¹ (g*x) (h*x)

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

omit [Group K] in
theorem norm_of_entry_bounds {x : E} {ε : ℝ} (he : ∀ i, |inner ℝ (b i) x| ≤ ε) :
    ‖x‖ ≤ Fintype.card ι * ε := by
  calc
    ‖x‖ = ‖∑ i, (b.repr x).ofLp i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖(b.repr x).ofLp i • b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ε := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, b.repr_apply_apply, Real.norm_eq_abs]
      exact he i
    _ = _ := by simp

omit [Group K] in
theorem opNorm_of_cols {T : E →L[ℝ] E} {ε : ℝ} (hp : 0 ≤ ε) (he : ∀ i, ‖T (b i)‖ ≤ ε) :
    ‖T‖ ≤ Fintype.card ι * ε := by
  apply T.opNorm_le_bound (by positivity)
  intro x
  calc
    ‖T x‖ = ‖T (∑ i, (b.repr x).ofLp i • b i)‖ := by rw [b.sum_repr]
    _ = ‖∑ i, (b.repr x).ofLp i • T (b i)‖ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖(b.repr x).ofLp i • T (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖x‖ * ε := by
      apply sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, b.repr_apply_apply]
      have hi := abs_real_inner_le_norm (b i) x
      rw [b.orthonormal.norm_eq_one, one_mul] at hi
      exact mul_le_mul hi (he i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

end DependentRotations.Mixing
