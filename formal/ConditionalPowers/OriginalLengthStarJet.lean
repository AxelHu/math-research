import ConditionalPowers.OriginalLengthStarRows
import ConditionalPowers.OriginalMixedStarJet
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology
namespace ConditionalPowers.OriginalLengthStarJet
open OriginalMixedStarArms OriginalMixedStarEdges OriginalMixedStarMaps OriginalMixedStarJet OriginalLengthStarRows OriginalStarMotion OriginalStarRows OriginalStarPatchMotion
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
def c {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X) (i:Fin s):ℝ:=
  weight (E i) (G (T i (z.1 i))) (G z.2)
def mat {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X):X→L[ℝ]V s:=
  pack s (fun i=>c E G T z i • R (arm (E i)) G z.2 (T i (z.1 i)))
def dp {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X):(Fin s→X)→L[ℝ](X→L[ℝ]V s):=
  (fderiv ℝ (mat E G T) z).comp (ContinuousLinearMap.inl ℝ (Fin s→X) X)
def output {s:ℕ} (E:Fin s→Edge Y) (a:Fin s→Y) (y:Y):V s:=(EuclideanSpace.equiv (Fin s) ℝ).symm (actual E a y)
omit [CompleteSpace Y] in
theorem at_center {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (a:Fin s→X) (x:X) (hx:DifferentiableAt ℝ G x) (sep:∀ i,G x≠G (T i (a i))):
    HasFDerivAt (fun y=>output E (pins G T a) (G y)) (mat E G T (a,x)) x:=by
  have v:=hasFDerivAt_pi.mpr (fun i=>OriginalLengthStarRows.derivative (E i) G hx (G (T i (a i))) (sep i))
  exact ((EuclideanSpace.equiv (Fin s) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x v
set_option maxHeartbeats 1000000 in
theorem smooth {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X) (hT:∀ i,AnalyticAt ℝ (T i) (z.1 i))
    (ha:∀ i,AnalyticAt ℝ G (T i (z.1 i))) (hx:AnalyticAt ℝ G z.2) (sep:∀ i,G z.2≠G (T i (z.1 i))):
    (∀ i,ContDiffAt ℝ 2 (fun q=>c E G T q i) z) ∧ ContDiffAt ℝ 2 (mat E G T) z ∧ ContDiffAt ℝ 1 (dp E G T) z:=by
  letI : NormedAddCommGroup (X→L[ℝ]V s):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup (((Fin s→X)×X)→L[ℝ](X→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedAddCommGroup ((Fin s→X)→L[ℝ](X→L[ℝ]V s)):=ContinuousLinearMap.toNormedAddCommGroup
  let B:=fun i:Fin s=>((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin s→X) X)).prod (ContinuousLinearMap.snd ℝ (Fin s→X) X)
  have cp (i):AnalyticAt ℝ (fun q:(Fin s→X)×X=>(G (T i (q.1 i)),G q.2)) z:=by
    have ui:AnalyticAt ℝ (fun q:(Fin s→X)×X=>q.1 i) z:=((ContinuousLinearMap.proj (R:=ℝ) i).comp (ContinuousLinearMap.fst ℝ (Fin s→X) X)).analyticAt _
    exact ((ha i).comp (f:=fun q:(Fin s→X)×X=>T i (q.1 i)) ((hT i).comp (f:=fun q:(Fin s→X)×X=>q.1 i) (x:=z) ui)).prod (hx.comp analyticAt_snd)
  have hc (i):ContDiffAt ℝ 2 (fun q=>c E G T q i) z:=(OriginalLengthStarRows.smooth (E i) _ (sep i)).comp z (cp i).contDiffAt
  have r (i):AnalyticAt ℝ (fun q:(Fin s→X)×X=>R (arm (E i)) G q.2 (T i (q.1 i))) z:=
    (OriginalMixedStarRows.analytic (arm (E i)) G (T i) _ _ (hT i) (ha i) hx (sep i)).comp (f:=B i) ((B i).analyticAt _)
  have all:ContDiffAt ℝ 2 (fun q=>fun i=>c E G T q i • R (arm (E i)) G q.2 (T i (q.1 i))) z:=contDiffAt_pi.2 fun i=>(hc i).smul (r i).contDiffAt
  have hm:ContDiffAt ℝ 2 (mat E G T) z:=(pack (E:=X) s).contDiff.contDiffAt.comp z all
  let S:=(ContinuousLinearMap.compL ℝ (Fin s→X) ((Fin s→X)×X) (X→L[ℝ]V s)).flip (ContinuousLinearMap.inl ℝ (Fin s→X) X)
  exact ⟨hc,hm,S.contDiff.contDiffAt.comp z (hm.fderiv_right (m:=1) (by norm_num))⟩
omit [CompleteSpace Y] in
theorem at_pin {s:ℕ} (E:Fin s→Edge Y) (G:X→Y) (T:Fin s→X→X) (z:(Fin s→X)×X) (h:DifferentiableAt ℝ (mat E G T) z):
    HasFDerivAt (fun a=>mat E G T (a,z.2)) (dp E G T z) z.1:=by
  have hr:HasFDerivAt (fun a:Fin s→X=>(a,z.2)) (ContinuousLinearMap.inl ℝ (Fin s→X) X) z.1:=(hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  exact h.hasFDerivAt.comp z.1 hr
#print axioms at_center
#print axioms smooth
#print axioms at_pin
end ConditionalPowers.OriginalLengthStarJet
