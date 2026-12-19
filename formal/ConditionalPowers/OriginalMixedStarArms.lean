import ConditionalPowers.OriginalAnalyticStarRows
import Mathlib.Tactic
noncomputable section
open Set Filter Function
open scoped RealInnerProductSpace Topology
namespace ConditionalPowers.OriginalMixedStarArms
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
/-- Each arm chooses dot product or its own real homogeneous squared norm. -/
inductive Arm (Y:Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  | dot
  | square (Q:Y→ℝ) (J:Y→Y→L[ℝ]ℝ) (hom:∀ (a:ℝ) v,Q (a • v)=a^2*Q v) (zero:∀ v,Q v=0 ↔ v=0)
      (an:∀ v,v≠0 → AnalyticAt ℝ J v) (der:∀ v,HasFDerivAt Q (J v) v)
def read (e:Arm Y) (p y:Y):ℝ:=match e with
  | .dot=>⟪p,y⟫
  | .square Q ..=>Q (y-p)
def cov (e:Arm Y) (p y:Y):Y→L[ℝ]ℝ:=match e with
  | .dot=>innerSL ℝ p
  | .square _ J ..=>J (y-p)
def R (e:Arm Y) (G:X→Y) (x z:X):X→L[ℝ]ℝ:=(cov e (G z) (G x)).comp (fderiv ℝ G x)
omit [FiniteDimensional ℝ X] in
theorem derivative (e:Arm Y) (G:X→Y) {x:X} (diff:DifferentiableAt ℝ G x) (z:X):
    HasFDerivAt (fun y=>read e (G z) (G y)) (R e G x z) x:=by
  cases e with
  | dot=>exact ((innerSL ℝ (G z)).hasFDerivAt).comp x diff.hasFDerivAt
  | square Q J hom zero an der=>exact (der (G x-G z)).comp x (diff.hasFDerivAt.sub_const (G z))
omit [FiniteDimensional ℝ X] in
theorem row_mem (e:Arm Y) (G:X→Y) (x z:X):(R e G x z).toLinearMap∈(fderiv ℝ G x).toLinearMap.dualMap.range:=
  ⟨(cov e (G z) (G x)).toLinearMap,rfl⟩
/-- The analytical span on every genuine open pin patch, pulled back through the specific invertible pin change of coordinates. -/
theorem span (e:Arm Y) {U B:Set X} (op:IsOpen U) (con:IsPreconnected U) (oB:IsOpen B) (ne:B.Nonempty) (T:X≃ₜX)
    (sub:T '' B⊆U) (G:X→Y) (an:AnalyticOnNhd ℝ G U) {x:X} (hx:x∈U):
    (fderiv ℝ G x).toLinearMap.dualMap.range ≤ Submodule.span ℝ {f|∃ a∈B,∃ b∈B,f=(R e G x (T a)).toLinearMap-(R e G x (T b)).toLinearMap}:=by
  have sp:OriginalAnalyticStarRows.differences (T '' B) (fun z=>(R e G x z).toLinearMap)=(fderiv ℝ G x).toLinearMap.dualMap.range:=by
    cases e with
    | dot=>exact OriginalAnalyticStarRows.dot_span op con (T.isOpenMap B oB) (ne.image T) sub G an x hx
    | square Q J hom zero ana der=>exact OriginalAnalyticStarRows.norm_span op con (T.isOpenMap B oB) (ne.image T) sub G an x hx Q J hom zero ana der
  rw [←sp];apply Submodule.span_mono
  rintro v ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,eq⟩;exact ⟨a,ha,b,hb,eq⟩
#print axioms derivative
#print axioms row_mem
#print axioms span
end ConditionalPowers.OriginalMixedStarArms
