import MultiplicativeConvolutions.OriginalRateKernelInvariant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The coordinate matrix of the genuine Euclidean orthogonal projection
with a prescribed kernel; the coordinate Pi space itself has the sup norm. -/
noncomputable section
namespace MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open scoped Classical InnerProductSpace
variable {I : Type*} [Fintype I]

def coords : EuclideanSpace ℝ I ≃ₗ[ℝ] (I→ℝ) := WithLp.linearEquiv 2 ℝ _

def orthRead (V : Submodule ℝ (I→ℝ)) : (I→ℝ)→ₗ[ℝ](I→ℝ) :=
  let c := coords (I:=I)
  let U := V.comap c.toLinearMap
  c.toLinearMap.comp (Uᗮ.starProjection.toLinearMap.comp c.symm.toLinearMap)

def orthMatrix (V : Submodule ℝ (I→ℝ)) : I→I→ℝ := LinearMap.toMatrix' (orthRead V)

theorem linear_orthMatrix (V : Submodule ℝ (I→ℝ)) : matrixLinear (orthMatrix V)=orthRead V := by
  apply LinearMap.ext
  intro x
  exact LinearMap.toMatrix'_mulVec (orthRead V) x

theorem orthMatrix_kernel (V : Submodule ℝ (I→ℝ)) : LinearMap.ker (matrixLinear (orthMatrix V))=V := by
  rw [linear_orthMatrix]
  let c := coords (I:=I)
  let U := V.comap c.toLinearMap
  ext x
  change c (Uᗮ.starProjection (c.symm x))=0 ↔ x∈V
  rw [map_eq_zero_iff c c.injective]
  change c.symm x∈LinearMap.ker Uᗮ.starProjection.toLinearMap ↔ x∈V
  rw [Submodule.ker_starProjection,Submodule.orthogonal_orthogonal]
  change c (c.symm x)∈V ↔ x∈V
  rw [c.apply_symm_apply]

end MultiplicativeConvolutions.EuclideanKernelProjection
