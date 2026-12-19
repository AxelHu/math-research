import MultiplicativeConvolutions.CompactProjectionParameters

/-! Transport between Euclidean orthogonal projections and the coefficient
matrices used by the entropy; no Euclidean structure is imposed on the
sup-norm coordinate space. -/
noncomputable section
namespace MultiplicativeConvolutions.CoordinateProjectionParameters
open Module Set
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.CompactProjectionParameters
open scoped Classical InnerProductSpace
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def readMatrix (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) : J→I→ℝ :=
  LinearMap.toMatrix' ((coords (I:=J)).toLinearMap.comp (T.toLinearMap.comp (coords (I:=I)).symm.toLinearMap))

theorem linear_readMatrix (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) :
    matrixLinear (readMatrix T)=(coords (I:=J)).toLinearMap.comp (T.toLinearMap.comp (coords (I:=I)).symm.toLinearMap) := by
  apply LinearMap.ext
  intro x
  exact LinearMap.toMatrix'_mulVec _ x

theorem continuous_readMatrix : Continuous (readMatrix (I:=I) (J:=J)) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  change Continuous (fun T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J=>
    (coords (I:=J)) (T ((coords (I:=I)).symm (Pi.single i 1))) j)
  have hc : Continuous (coords (I:=J)) := (coords (I:=J)).toLinearMap.continuous_of_finiteDimensional
  exact ((continuous_apply j).comp hc).comp (continuous_id.clm_apply continuous_const)

theorem rank_readMatrix (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J) :
    finrank ℝ (LinearMap.range (matrixLinear (readMatrix T)))=rankN T := by
  rw [linear_readMatrix,LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearEquiv.finrank_map_eq]
  rfl

def proj (V : Submodule ℝ (I→ℝ)) : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I :=
  (V.comap (coords (I:=I)).toLinearMap)ᗮ.starProjection

theorem readMatrix_proj (V : Submodule ℝ (I→ℝ)) : readMatrix (proj V)=orthMatrix V := rfl

theorem rank_proj_complement (V : Submodule ℝ (I→ℝ)) : rankN (1-proj V)=finrank ℝ V := by
  let c := coords (I:=I)
  let U := V.comap c.toLinearMap
  have he : 1-proj V=U.starProjection := by
    change 1-Uᗮ.starProjection=U.starProjection
    rw [U.starProjection_orthogonal'];abel
  rw [he,rankN,Submodule.range_starProjection]
  exact (c.ofSubmodules U V (Submodule.map_comap_eq_of_surjective c.surjective V)).finrank_eq

theorem proj_mem (V : Submodule ℝ (I→ℝ)) :
    proj V∈family (Fintype.card I-finrank ℝ V) (finrank ℝ V) := by
  refine ⟨isStarProjection_starProjection,?_ ,(rank_proj_complement V).le⟩
  rw [←rank_readMatrix,readMatrix_proj]
  have h := (matrixLinear (orthMatrix V)).finrank_range_add_finrank_ker
  rw [orthMatrix_kernel,Module.finrank_pi] at h
  omega

end MultiplicativeConvolutions.CoordinateProjectionParameters
