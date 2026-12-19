import ConditionalPowers.OriginalMixedStarRows
import ConditionalPowers.OriginalPinSeparatedRows
import ConditionalPowers.OriginalPinOpenMotion
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology
namespace ConditionalPowers.OriginalMixedStarJet
open OriginalMixedStarArms OriginalMixedStarRows OriginalStarPatchMotion OriginalStarMotion OriginalStarRows
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
def matrix {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X):X→L[ℝ]V s:=rows arm G T z.1 z.2
def pinDer {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X):(Fin s→X)→L[ℝ](X→L[ℝ]V s):=
  (fderiv ℝ (matrix arm G T) z).comp (ContinuousLinearMap.inl ℝ (Fin s→X) X)
theorem analytic {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X) (hT:∀ i,AnalyticAt ℝ (T i) (z.1 i))
    (ha:∀ i,AnalyticAt ℝ G (T i (z.1 i))) (hx:AnalyticAt ℝ G z.2) (sep:∀ i,G z.2≠G (T i (z.1 i))):
    AnalyticAt ℝ (matrix arm G T) z ∧ AnalyticAt ℝ (pinDer arm G T) z:=by
  letI : NormedAddCommGroup (X→L[ℝ]V s):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (((Fin s→X)×X)→L[ℝ](X→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup ((Fin s→X)→L[ℝ](X→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  let M:=matrix arm G T
  have part (i:Fin s):AnalyticAt ℝ (fun v:(Fin s→X)×X=>R (arm i) G v.2 (T i (v.1 i))) z:=by
    let B:((Fin s→X)×X)→L[ℝ](X×X):=((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin s→X) X)).prod (ContinuousLinearMap.snd ℝ (Fin s→X) X)
    exact (OriginalMixedStarRows.analytic (arm i) G (T i) _ _ (hT i) (ha i) hx (sep i)).comp (f:=B) (B.analyticAt _)
  have fam:AnalyticAt ℝ (fun v:(Fin s→X)×X=>fun i=>R (arm i) G v.2 (T i (v.1 i))) z:=analyticAt_pi_iff.mpr part
  have h:AnalyticAt ℝ M z:=(pack (E:=X) s).analyticAt _ |>.comp fam
  let V':=(ContinuousLinearMap.compL ℝ (Fin s→X) ((Fin s→X)×X) (X→L[ℝ]V s)).flip (ContinuousLinearMap.inl ℝ (Fin s→X) X)
  exact ⟨h,(V'.analyticAt _).comp h.fderiv⟩
omit [CompleteSpace Y] in
theorem actual {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X) (h:AnalyticAt ℝ (matrix arm G T) z):
    HasFDerivAt (fun a=>matrix arm G T (a,z.2)) (pinDer arm G T z) z.1:=by
  have hr:HasFDerivAt (fun a:Fin s→X=>(a,z.2)) (ContinuousLinearMap.inl ℝ (Fin s→X) X) z.1:=(hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact h.differentiableAt.hasFDerivAt.comp z.1 hr
#print axioms analytic
#print axioms actual
end ConditionalPowers.OriginalMixedStarJet
