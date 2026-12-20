import ConditionalPowers.OriginalReturnNear
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The orthogonal quotient in a fixed Euclidean realization. Neither
operator constant depends on the subspace. The input may carry the
supremum norm of a product of Euclidean spaces. -/

noncomputable section
open Set Real MeasureTheory
open scoped Classical InnerProductSpace
namespace ConditionalPowers.OriginalReturnInformation
open OriginalSourceFamilies OriginalReturnClass OriginalReturnWeights
open EntropyFromLabels FibreMeasure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {J : Type} [Fintype J]

def orthogonal (e : E ≃L[ℝ] Y) (u : Y ≃L[ℝ] (J → ℝ)) (V : Submodule ℝ E) :
    E →L[ℝ] (J → ℝ) :=
  u.toContinuousLinearMap.comp
    ((V.map e.toLinearEquiv.toLinearMap)ᗮ.starProjection.comp e.toContinuousLinearMap)

theorem orthogonal_bounds (e : E ≃L[ℝ] Y) (u : Y ≃L[ℝ] (J → ℝ)) (V : Submodule ℝ E) :
    QuotientBounds V (orthogonal e u V)
      (‖u.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖)
      (‖e.symm.toContinuousLinearMap‖ * ‖u.symm.toContinuousLinearMap‖) := by
  let W := V.map e.toLinearEquiv.toLinearMap
  refine ⟨?_, by positivity, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [mul_assoc]
    exact (u.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left
        ((Wᗮ.norm_starProjection_apply_le (e x)).trans (e.toContinuousLinearMap.le_opNorm _))
        (norm_nonneg _))
  · intro v hv
    have mem : e v ∈ W := ⟨v,hv,rfl⟩
    change u (Wᗮ.starProjection (e v)) = 0
    rw [Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_eq_self_iff.mpr mem, sub_self, map_zero]
  · intro x
    have mem : W.starProjection (e x) ∈ W := (W.orthogonalProjection (e x)).property
    obtain ⟨v,hv,h⟩ := mem
    change e v = W.starProjection (e x) at h
    refine ⟨v,hv,?_⟩
    let z := Wᗮ.starProjection (e x)
    have ez : e.symm z = x-v := by
      dsimp [z]
      rw [Submodule.starProjection_orthogonal_val,←h,map_sub,
        e.symm_apply_apply,e.symm_apply_apply]
    have hz : ‖z‖ ≤ ‖u.symm.toContinuousLinearMap‖ * ‖u z‖ := by
      simpa only [ContinuousLinearEquiv.coe_coe, u.symm_apply_apply] using
        u.symm.toContinuousLinearMap.le_opNorm (u z)
    rw [←ez,mul_assoc]
    exact (e.symm.toContinuousLinearMap.le_opNorm z).trans
      (mul_le_mul_of_nonneg_left hz (norm_nonneg _))

end ConditionalPowers.OriginalReturnInformation
