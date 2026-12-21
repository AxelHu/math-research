import PhaseScales.Bordered
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block

/-!
# Matrix form of the bordered rank identity

The variable and constraint coordinate systems may be indexed by any
two finite types. Keeping every constraint row gives a single integral
matrix for all reductions, even at primes where the constraint rank drops.
-/

namespace PhaseScales

open Module LinearMap Matrix

variable {K I J : Type*}

/-- The augmented matrix, with all constraint rows retained. -/
def augmented [Zero K] (D : Matrix I I K) (M : Matrix J I K) : Matrix (I ⊕ J) (I ⊕ J) K :=
  Matrix.fromBlocks D M.transpose M 0

variable [Field K] [Fintype I] [Fintype J]
open scoped Classical

/-- Identify a coordinate vector with the functional it represents. -/
noncomputable def dotDual (K I : Type*) [Field K] [Fintype I] :
    (I → K) ≃ₗ[K] Dual K (I → K) :=
  (LinearEquiv.piRing K K I K).symm

theorem dotDual_apply (x y : I → K) : dotDual K I x y = y ⬝ᵥ x := by
  rw [dotDual, LinearEquiv.piRing_symm_apply]
  rfl

theorem dotDual_transpose (M : Matrix J I K) (y : J → K) :
    dotDual K I (M.transpose *ᵥ y) = M.mulVecLin.dualMap (dotDual K J y) := by
  apply LinearMap.ext
  intro x
  change dotDual K I _ x = dotDual K J y (M *ᵥ x)
  rw [dotDual_apply, dotDual_apply, dotProduct_comm x, dotProduct_comm _ y,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- The form restricted to the constraint kernel in both arguments. -/
noncomputable def constrainedForm (D : Matrix I I K) (M : Matrix J I K) :
    ker M.mulVecLin →ₗ[K] Dual K (ker M.mulVecLin) :=
  restricted ((dotDual K I).toLinearMap.comp D.mulVecLin) M.mulVecLin

omit [Fintype J] in
theorem constrainedForm_apply (D : Matrix I I K) (M : Matrix J I K) (x y : ker M.mulVecLin) :
    constrainedForm D M x y = y.val ⬝ᵥ (D *ᵥ x.val) :=
  dotDual_apply _ _

private theorem rank_transport {X Y Z W : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [Module K X] [Module K Y] [Module K Z] [Module K W]
    (A : X →ₗ[K] Y) (B : Z →ₗ[K] W) (a : X ≃ₗ[K] Z) (b : Y ≃ₗ[K] W)
    (h : ∀ x, b (A x) = B (a x)) : finrank K (range A) = finrank K (range B) := by
  have eq : b.toLinearMap.comp A = B.comp a.toLinearMap := LinearMap.ext h
  rw [← range_comp_of_range_eq_top B a.range, ← eq, range_comp, LinearEquiv.finrank_map_eq]

/-- Exact rank of the full augmented matrix. The upper-left matrix need
not be symmetric for this identity. -/
theorem augmented_rank (D : Matrix I I K) (M : Matrix J I K) :
    (augmented D M).rank =
      finrank K (range (constrainedForm D M)) + 2 * M.rank := by
  let e := LinearEquiv.sumArrowLequivProdArrow I J K K
  let a := e.trans ((LinearEquiv.refl K (I → K)).prodCongr (dotDual K J))
  let b := e.trans ((dotDual K I).prodCongr (LinearEquiv.refl K (J → K)))
  let d := (dotDual K I).toLinearMap.comp D.mulVecLin
  change finrank K (range (augmented D M).mulVecLin) =
    finrank K (range (restricted d M.mulVecLin)) + 2 * finrank K (range M.mulVecLin)
  rw [← border_rank]
  apply rank_transport _ _ a b
  intro v
  change b (augmented D M *ᵥ v) = _
  rw [augmented, fromBlocks_mulVec, zero_mulVec, add_zero]
  apply Prod.ext
  · change dotDual K I (D *ᵥ (v ∘ Sum.inl) + M.transpose *ᵥ (v ∘ Sum.inr)) = _
    rw [map_add, dotDual_transpose]
    rfl
  · rfl

theorem constrained_rank_eq_sub (D : Matrix I I K) (M : Matrix J I K) :
    finrank K (range (constrainedForm D M)) = (augmented D M).rank - 2 * M.rank := by
  rw [augmented_rank, Nat.add_sub_cancel]

end PhaseScales
