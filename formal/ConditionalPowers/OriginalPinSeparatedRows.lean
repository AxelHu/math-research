import ConditionalPowers.OriginalStarPatchMotion
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalPinSeparatedRows
open OriginalStarMotion OriginalStarRows OriginalStarPatchMotion
variable {X E:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Exact derivative identity for isolated pin coordinates, valid on the entire differentiable patch, not just at a generic point. -/
theorem identity {s:ℕ} (R:Fin s→X→E→L[ℝ]ℝ) (a:Fin s→X) (df:∀ i,DifferentiableAt ℝ (R i) (a i)):
    let P:=fun z:Fin s→X=>pack (E:=E) s (fun j=>R j (z j))
    ∀ i j:Fin s,∀ u:Fin s→X,row (fderiv ℝ P a (Pi.single i (u i))) j=if j=i then row (fderiv ℝ P a u) j else 0:=by
  classical
  intro P
  let der:=ContinuousLinearMap.pi (fun j=>(fderiv ℝ (R j) (a j)).comp (ContinuousLinearMap.proj (R:=ℝ) j))
  have rows:HasFDerivAt (fun b:Fin s→X=>fun j=>R j (b j)) der a:=hasFDerivAt_pi.mpr
    (fun j=>(df j).hasFDerivAt.comp a (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin s=>X) j).hasFDerivAt)
  have diff:fderiv ℝ P a=(pack s).comp der:=((pack s).hasFDerivAt.comp a rows).fderiv
  intro i j u
  simp only [diff,ContinuousLinearMap.comp_apply,OriginalStarPatchMotion.get]
  change (fderiv ℝ (R j) (a j) ((Pi.single i (u i):Fin s→X) j)).toLinearMap=if j=i then (fderiv ℝ (R j) (a j) (u j)).toLinearMap else 0
  split_ifs with he
  · subst j;simp
  · simp [Pi.single_eq_of_ne he]
#print axioms identity
end ConditionalPowers.OriginalPinSeparatedRows
