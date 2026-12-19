import MultiplicativeConvolutions.CoordinateProjectionParameters

/-! The rank incidence in Euclidean operator coordinates equals exactly
the original coordinate differential restricted to the kernel plane. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectionRestrictionRank
open Module Set
open MultiplicativeConvolutions.EuclideanKernelProjection
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters
open scoped Classical InnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J]

theorem rank_complement_restriction (T : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (V : Submodule ℝ (I→ℝ)) :
    rankN (T.comp (1-proj V))=finrank ℝ (LinearMap.range ((matrixLinear (readMatrix T)).domRestrict V)) := by
  let c := coords (I:=I)
  let d := coords (I:=J)
  let U := V.comap c.toLinearMap
  have he : 1-proj V=U.starProjection := by
    change 1-Uᗮ.starProjection=U.starProjection
    rw [U.starProjection_orthogonal'];abel
  have hV : U.map c.toLinearMap=V := Submodule.map_comap_eq_of_surjective c.surjective V
  have hM : V.map (matrixLinear (readMatrix T))=(U.map T.toLinearMap).map d.toLinearMap := by
    rw [←hV]
    simp only [←Submodule.map_comp]
    apply congrArg (fun G=>U.map G)
    apply LinearMap.ext
    intro x
    funext j
    rw [linear_readMatrix]
    change (d (T (c.symm (c x)))) j=(d (T x)) j
    rw [c.symm_apply_apply]
  rw [he,rankN,ContinuousLinearMap.coe_comp,LinearMap.range_comp,Submodule.range_starProjection,
    LinearMap.range_domRestrict,hM,LinearEquiv.finrank_map_eq]

end MultiplicativeConvolutions.ProjectionRestrictionRank
