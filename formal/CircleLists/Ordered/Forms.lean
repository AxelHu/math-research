import CircleLists.Ordered.Compression
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Read matrix order through the actual Euclidean norms of the adjoint and its input. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W : Type*} [Fintype Z] [Fintype W]

theorem vector_norm (x : EuclideanSpace ℂ Z) :
    star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotProduct_comm,←EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K]
  exact (Complex.ofReal_pow _ _).symm

theorem gram_form (T : Matrix Z W ℂ) (x : Z → ℂ) :
    star x ⬝ᵥ ((gram T) *ᵥ x) =
      star (Tᴴ *ᵥ x) ⬝ᵥ (Tᴴ *ᵥ x) := by
  rw [gram,←mulVec_mulVec,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]

variable [DecidableEq Z]

theorem adjoint_le {T : Matrix Z W ℂ} {c : ℝ}
    (h : gram T ≤ c • (1 : Matrix Z Z ℂ)) (x : EuclideanSpace ℂ Z) :
    ‖(EuclideanSpace.equiv W ℂ).symm (Tᴴ *ᵥ x)‖^2 ≤ c * ‖x‖^2 := by
  have he := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.sub_mulVec,dotProduct_sub,sub_nonneg,gram_form] at he
  erw [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul] at he
  have hu := vector_norm ((EuclideanSpace.equiv W ℂ).symm (Tᴴ *ᵥ x))
  change star (Tᴴ *ᵥ x.ofLp) ⬝ᵥ (Tᴴ *ᵥ x.ofLp) = _ at hu
  erw [hu,vector_norm,Complex.real_smul,←Complex.ofReal_mul,Complex.real_le_real] at he
  exact he

end CircleLists.Ordered
