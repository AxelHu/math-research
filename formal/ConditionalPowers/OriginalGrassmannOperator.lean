import ConditionalPowers.OriginalMovingProjection
import ConditionalPowers.OriginalGrassmannChart
import Mathlib.Tactic
noncomputable section
open Function Set
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalGrassmannOperator
variable {X Y V U:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
local instance completeX:CompleteSpace X:=FiniteDimensional.complete ℝ X
local instance completeV:CompleteSpace V:=FiniteDimensional.complete ℝ V
local instance completeY:CompleteSpace Y:=FiniteDimensional.complete ℝ Y
local instance completeK (P:X→L[ℝ]V):CompleteSpace P.ker:=P.isClosed_ker.isComplete.completeSpace_coe
def eval (θ:V):(Y→L[ℝ]V)→L[ℝ]Y:=
  ((ContinuousLinearMap.apply ℝ Y) θ).comp (ContinuousLinearMap.adjoint (𝕜:=ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
theorem eval_onto (θ:V) (hn:θ≠0):Surjective (eval (Y:=Y) θ):=by
  intro y;obtain ⟨M,hM⟩:=OriginalPlaneFunctional.eval_onto θ hn y
  exact ⟨M.toContinuousLinearMap,hM⟩
def op (C:U→L[ℝ](Y→L[ℝ]V)) (P:X→L[ℝ]V) (J:X→L[ℝ]Y) (θ:V):U→L[ℝ]X:=
  (OriginalMovingProjection.formula P).comp (J.adjoint.comp ((eval θ).comp C))
/-- Actual parameter test T Jᵀ Hᵀ θ represented in the ambient source.
Its rank is exactly that of J on ker P for every nonzero frequency. -/
theorem rank (C:U→L[ℝ](Y→L[ℝ]V)) (hC:Surjective C)
    (P:X→L[ℝ]V) (hs:Surjective P) (J:X→L[ℝ]Y) (θ:V) (hn:θ≠0):
    Module.finrank ℝ (op C P J θ).toLinearMap.range=Module.finrank ℝ (J.toLinearMap.domRestrict P.ker).range:=by
  let A:=J.comp P.ker.subtypeL
  let Z:=(eval θ).comp C
  have eq:(op C P J θ).toLinearMap=P.ker.subtype.comp (A.toLinearMap.adjoint.comp Z.toLinearMap):=by
    ext u
    change OriginalMovingProjection.formula P (J.adjoint (Z u))=P.ker.subtypeL (A.adjoint (Z u))
    rw [OriginalMovingProjection.eq_projection P hs]
    have ha:A.adjoint=P.ker.orthogonalProjection.comp J.adjoint:=(ContinuousLinearMap.adjoint_comp J P.ker.subtypeL).trans (congrArg (fun Q=>Q.comp J.adjoint) P.ker.adjoint_subtypeL)
    rw [ha];rfl
  have onto:Surjective Z:=(eval_onto θ hn).comp hC
  rw [eq,LinearMap.range_comp,Submodule.finrank_map_subtype_eq,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto),LinearMap.finrank_range_adjoint]
  rfl
theorem actual (C:U→L[ℝ](Y→L[ℝ]V)) (P:X→L[ℝ]V) (hs:Surjective P) (J:X→L[ℝ]Y) (θ:V) (u:U):
    op C P J θ u=P.ker.subtypeL (P.ker.orthogonalProjection (((C u).comp J).adjoint θ)):=by
  rw [ContinuousLinearMap.adjoint_comp]
  change OriginalMovingProjection.formula P (J.adjoint ((C u).adjoint θ))=_
  rw [OriginalMovingProjection.eq_projection P hs];rfl
theorem continuousAt_op (C:U→L[ℝ](Y→L[ℝ]V)) (z:(X→L[ℝ]V)×(X→L[ℝ]Y)×V) (hs:Surjective z.1):
    ContinuousAt (fun x:(X→L[ℝ]V)×(X→L[ℝ]Y)×V=>op C x.1 x.2.1 x.2.2) z:=by
  have h₁:Continuous (fun x:(X→L[ℝ]V)×(X→L[ℝ]Y)×V=>x.2.1.adjoint):=
    ContinuousLinearMap.adjoint.continuous.comp (continuous_fst.comp continuous_snd)
  have ht:Continuous (fun θ:V=>eval (Y:=Y) θ):=
    (ContinuousLinearMap.apply ℝ Y).continuous.clm_comp continuous_const
  exact ((OriginalMovingProjection.continuousAt_formula z.1 hs).comp continuousAt_fst).clm_comp
    (h₁.continuousAt.clm_comp (((ht.comp (continuous_snd.comp continuous_snd)).continuousAt).clm_comp continuousAt_const))
#print axioms rank
#print axioms actual
#print axioms continuousAt_op
end ConditionalPowers.OriginalGrassmannOperator
