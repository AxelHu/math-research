import ConditionalPowers.OriginalMixedStarArms
import ConditionalPowers.OriginalStarPatchMotion
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalMixedStarRows
open OriginalMixedStarArms OriginalStarPatchMotion
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
omit [FiniteDimensional ℝ X] in
/-- Away from genuine coincidences the pin-and-centre row is jointly analytic; the norm is not required to be analytic at zero. -/
theorem analytic (arm:Arm Y) (G:X→Y) (T:X→X) (z x:X) (hT:AnalyticAt ℝ T z) (ha:AnalyticAt ℝ G (T z)) (hx:AnalyticAt ℝ G x) (diff:G x≠G (T z)):
    AnalyticAt ℝ (fun v:X×X=>R arm G v.2 (T v.1)) (z,x):=by
  have aff:AnalyticAt ℝ (fun v:X×X=>T v.1) (z,x):=hT.comp analyticAt_fst
  have pin:AnalyticAt ℝ (fun v:X×X=>G (T v.1)) (z,x):=ha.comp (f:=fun v:X×X=>T v.1) (x:=(z,x)) aff
  have cen:AnalyticAt ℝ (fun v:X×X=>G v.2) (z,x):=hx.comp analyticAt_snd
  have jac:AnalyticAt ℝ (fun v:X×X=>fderiv ℝ G v.2) (z,x):=hx.fderiv.comp analyticAt_snd
  have cov':AnalyticAt ℝ (fun v:X×X=>cov arm (G (T v.1)) (G v.2)) (z,x):=by
    cases arm with
    | dot=>exact ((innerSL ℝ (E:=Y):Y→L[ℝ](Y→L[ℝ]ℝ)).analyticAt _).comp pin
    | square Q J hom zero an hd=>exact (an _ (sub_ne_zero.mpr diff)).comp (f:=fun v:X×X=>G v.2-G (T v.1)) (x:=(z,x)) (cen.sub pin)
  exact ((ContinuousLinearMap.compL ℝ X Y ℝ).analyticAt_bilinear _).comp (cov'.prod jac)
/-- The original mixed squared-length/dot star and its actual central differential. -/
def observe {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (a:Fin s→X) (x:X):OriginalStarMotion.V s:=
  (EuclideanSpace.equiv (Fin s) ℝ).symm (fun i=>read (arm i) (G (T i (a i))) (G x))
def rows {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (a:Fin s→X) (x:X):X→L[ℝ]OriginalStarMotion.V s:=
  pack s fun i=>R (arm i) G x (T i (a i))
omit [CompleteSpace Y] in
theorem derivative {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (T:Fin s→X→X) (a:Fin s→X) (x:X) (hx:DifferentiableAt ℝ G x):
    HasFDerivAt (observe arm G T a) (rows arm G T a x) x:=by
  have h:=hasFDerivAt_pi.mpr (fun i=>OriginalMixedStarArms.derivative (arm i) G hx (T i (a i)))
  exact ((EuclideanSpace.equiv (Fin s) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp x h
#print axioms analytic
#print axioms derivative
end ConditionalPowers.OriginalMixedStarRows
