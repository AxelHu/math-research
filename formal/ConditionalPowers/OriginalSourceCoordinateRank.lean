import ConditionalPowers.OriginalGenericRank
import ConditionalPowers.OriginalChartStrictness
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalSourceCoordinateRank
open OriginalChartStrictness OriginalGenericRank
variable {X F Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def pull (e:X≃L[ℝ]F) (V:Submodule ℝ F):Submodule ℝ X:=V.comap e.toLinearMap
theorem pull_top (e:X≃L[ℝ]F):pull e ⊤=⊤:=rfl
theorem rank (e:X≃L[ℝ]F) (P:X→L[ℝ]Y) (V:Submodule ℝ F):
    rk P (pull e V)=rk (P.comp e.symm.toContinuousLinearMap) V:=by
  have eq:(P.comp (pull e V).subtypeL).range=((P.comp e.symm.toContinuousLinearMap).comp V.subtypeL).range:=by
    ext y;constructor
    · rintro ⟨v,rfl⟩
      refine ⟨⟨e v.val,v.property⟩,?_⟩
      change P (e.symm (e v.val))=P v.val
      rw [e.symm_apply_apply]
    · rintro ⟨v,rfl⟩
      have mem:e.symm v.val∈pull e V:=by change e (e.symm v.val)∈V;rw [e.apply_symm_apply];exact v.property
      exact ⟨⟨e.symm v.val,mem⟩,rfl⟩
  exact congrArg (fun W:Submodule ℝ Y=>Module.finrank ℝ W) eq
theorem restricted [FiniteDimensional ℝ Y] (D:F→L[ℝ]Y) (V:Submodule ℝ F):rk D V≤Module.finrank ℝ D.range:=by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩;exact ⟨x.val,rfl⟩
theorem right_inv (e:X≃L[ℝ]F) (P:X→L[ℝ]Y):(P.comp e.symm.toContinuousLinearMap).comp e.toContinuousLinearMap=P:=by
  ext x;change P (e.symm (e x))=P x;rw [e.symm_apply_apply]
theorem left_inv (e:X≃L[ℝ]F) (P:F→L[ℝ]Y):(P.comp e.toContinuousLinearMap).comp e.symm.toContinuousLinearMap=P:=by
  ext x;change P (e (e.symm x))=P x;rw [e.apply_symm_apply]
theorem differential (e:X≃L[ℝ]F) {g:F→Y} {x:F} (an:AnalyticAt ℝ g x) (V:Submodule ℝ F):
    rk (fderiv ℝ (g ∘ e) (e.symm x)) (pull e V)=rk (fderiv ℝ g x) V:=by
  have h:AnalyticAt ℝ g (e (e.symm x)):=by simpa using an
  rw [(h.differentiableAt.hasFDerivAt.comp (e.symm x) e.toContinuousLinearMap.hasFDerivAt).fderiv,rank,left_inv,e.apply_symm_apply]
#print axioms differential
end ConditionalPowers.OriginalSourceCoordinateRank
