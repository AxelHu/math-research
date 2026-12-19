import MultiplicativeConvolutions.WeightedCriterion
import MultiplicativeConvolutions.ArmReadoutSplitting

/-! The section-7 projected-column independence is exactly the injectivity condition on the selected coordinate readout used in the entropy bound. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectedColumnRank
open Set Module
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.EuclideanKernelProjection MultiplicativeConvolutions.ArmReadoutSplitting
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open scoped Classical
variable {I : Type*} [Fintype I]
theorem independent_part (V : Submodule ℝ (E I)) (p : I→Prop)
    (hs : LinearIndependent ℝ (fun i : Subtype p=>Vᗮ.orthogonalProjection (coordinate i.val))) :
    Function.Injective (matrixLinear (matrixPart (readMatrix Vᗮ.starProjection) p)):=by
  let T : Vᗮ→ₗ[ℝ](I→ℝ):=coords.toLinearMap.comp Vᗮ.subtype
  have hT : Function.Injective T:=coords.injective.comp Subtype.val_injective
  have h := (Fintype.linearIndependent_iff.mp (hs.map' T (LinearMap.ker_eq_bot.mpr hT)))
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  funext i
  apply h w _ i
  funext j
  have H:=congrFun hw j
  change (∑ k : Subtype p, readMatrix Vᗮ.starProjection j k.val*w k)=0 at H
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  simpa only [mul_comm] using H
end MultiplicativeConvolutions.ProjectedColumnRank
