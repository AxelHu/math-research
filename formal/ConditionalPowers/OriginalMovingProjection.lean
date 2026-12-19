import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic
noncomputable section
open Function Set
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalMovingProjection
variable {X V:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeV:CompleteSpace V:=FiniteDimensional.complete ℝ V
local instance completeK (P:X→L[ℝ]V):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
def gram (P:X→L[ℝ]V):V→L[ℝ]V:=P.comp P.adjoint
def formula (P:X→L[ℝ]V):X→L[ℝ]X:=ContinuousLinearMap.id ℝ X-P.adjoint.comp ((Ring.inverse (gram P)).comp P)
theorem gram_unit (P:X→L[ℝ]V) (hs:Surjective P):IsUnit (gram P):=by
  have hker:(gram P).ker=⊥:=by
    change (P.comp P.adjoint).ker=⊥
    rw [P.ker_self_comp_adjoint,←P.orthogonal_range,LinearMap.range_eq_top.mpr hs,Submodule.top_orthogonal_eq_bot]
  have hi:=LinearMap.ker_eq_bot.mp hker
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
/-- Continuous fixed-target representation of the moving orthogonal
projection, without a continuous choice of kernel basis. -/
theorem eq_projection (P:X→L[ℝ]V) (hs:Surjective P):
    formula P=P.ker.subtypeL.comp P.ker.orthogonalProjection := by
  ext x
  let y:=(Ring.inverse (gram P)) (P x)
  have hPy:P (P.adjoint y)=P x:=congrArg (fun A:V→L[ℝ]V=>A (P x)) (Ring.mul_inverse_cancel (gram P) (gram_unit P hs))
  change x-P.adjoint y=P.ker.starProjection x
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change P (x-P.adjoint y)=0; rw [map_sub,hPy,sub_self]
  · intro w hw;rw [sub_sub_cancel,ContinuousLinearMap.adjoint_inner_left];change ⟪y,P w⟫=0
    rw [show P w=0 from hw,inner_zero_right]
theorem continuousAt_formula (P:X→L[ℝ]V) (hs:Surjective P):ContinuousAt formula P:=by
  have hc:Continuous (fun P:X→L[ℝ]V=>P.adjoint):=ContinuousLinearMap.adjoint.continuous
  have hg:Continuous gram:=continuous_id.clm_comp hc
  have hu:=gram_unit P hs
  have hi:ContinuousAt Ring.inverse (gram P):=hu.unit_spec ▸ NormedRing.inverse_continuousAt hu.unit
  exact continuousAt_const.sub (hc.continuousAt.clm_comp ((hi.comp hg.continuousAt).clm_comp continuousAt_id))
#print axioms eq_projection
#print axioms continuousAt_formula
end ConditionalPowers.OriginalMovingProjection
