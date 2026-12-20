import ExposureLength.PairBase

/-! The two restrictions and zero extensions are contractions
for the maximum norm on a product. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem left_norm (q g : E × V →ₗ[ℝ] ℝ) :
    ‖LinearMap.toContinuousLinearMap (left q-left g)‖ ≤
      ‖LinearMap.toContinuousLinearMap (q-g)‖ := by
  let A := LinearMap.toContinuousLinearMap (q-g)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have he : ‖(x,(0:V))‖ = ‖x‖ := by
    rw [Prod.norm_def]
    exact max_eq_left (by simp)
  exact (A.le_opNorm (x,0)).trans_eq (congrArg (‖A‖ * ·) he)

theorem right_norm (q g : E × V →ₗ[ℝ] ℝ) :
    ‖LinearMap.toContinuousLinearMap (right q-right g)‖ ≤
      ‖LinearMap.toContinuousLinearMap (q-g)‖ := by
  let A := LinearMap.toContinuousLinearMap (q-g)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  have he : ‖((0:E),y)‖ = ‖y‖ := by
    rw [Prod.norm_def]
    exact max_eq_right (by simp)
  exact (A.le_opNorm (0,y)).trans_eq (congrArg (‖A‖ * ·) he)

theorem first_norm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (q g : E →ₗ[ℝ] ℝ) :
    ‖LinearMap.toContinuousLinearMap (first V q-first V g)‖ ≤
      ‖LinearMap.toContinuousLinearMap (q-g)‖ := by
  let A := LinearMap.toContinuousLinearMap (q-g)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have hb : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  exact (A.le_opNorm z.1).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem second_norm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q g : V →ₗ[ℝ] ℝ) :
    ‖LinearMap.toContinuousLinearMap (second E q-second E g)‖ ≤
      ‖LinearMap.toContinuousLinearMap (q-g)‖ := by
  let A := LinearMap.toContinuousLinearMap (q-g)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  have hb : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  exact (A.le_opNorm z.2).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

end TangentChains.Pair
