import ConditionalPowers.OriginalMixedStarJet
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalMixedStarMaps
open OriginalMixedStarArms OriginalMixedStarRows OriginalMixedStarJet OriginalStarMotion OriginalStarPatchMotion
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
/-- The geometric observation in actual image coordinates rather than in addresses/parameters. -/
def out {s:ℕ} (arm:Fin s→Arm Y) (p:Fin s→Y) (y:Y):V s:=(EuclideanSpace.equiv (Fin s) ℝ).symm (fun i=>read (arm i) (p i) y)
def pins {s:ℕ} (G:X→Y) (T:Fin s→X→X) (a:Fin s→X):Fin s→Y:=fun i=>G (T i (a i))
omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem read_cont (a:Arm Y):Continuous (fun z:Y×Y=>read a z.1 z.2):=by
  cases a with
  | dot=>exact continuous_inner
  | square Q J hom zero an hd=>exact (continuous_iff_continuousAt.mpr fun x=>(hd x).continuousAt).comp (continuous_snd.sub continuous_fst)
theorem mout {s:ℕ} (arm:Fin s→Arm Y):Measurable (fun z:(Fin s→Y)×Y=>out arm z.1 z.2):=by
  apply (EuclideanSpace.equiv (Fin s) ℝ).symm.continuous.measurable.comp
  apply measurable_pi_lambda;intro i
  have h:Measurable (fun z:(Fin s→Y)×Y=>(z.1 i,z.2)):=((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact (read_cont (arm i)).measurable.comp h
omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] in
theorem mpins {s:ℕ} (G:X→Y) (mg:Measurable G) (T:Fin s→X→X) (mt:∀ i,Measurable (T i)):Measurable (pins G T):=
  measurable_pi_lambda _ fun i=>mg.comp ((mt i).comp (measurable_pi_apply i))
omit [BorelSpace X] in
/-- Section measurability also covers the diagonal and parameters outside the analytic source domain. No differentiability or continuity of the gradient there is assumed. -/
theorem matrix_section {s:ℕ} (arm:Fin s→Arm Y) (G:X→Y) (mg:Measurable G) (T:Fin s→X→X) (mt:∀ i,Measurable (T i)) (x:X)
    [MeasurableSpace (X→L[ℝ]V s)] [BorelSpace (X→L[ℝ]V s)]:Measurable (fun a=>matrix arm G T (a,x)):=by
  letI : MeasurableSpace (Y→L[ℝ]ℝ):=borel _
  letI : BorelSpace (Y→L[ℝ]ℝ):=⟨rfl⟩
  letI : MeasurableSpace (X→L[ℝ]ℝ):=borel _
  letI : BorelSpace (X→L[ℝ]ℝ):=⟨rfl⟩
  have each (i:Fin s):Measurable (fun a:Fin s→X=>R (arm i) G x (T i (a i))):=by
    let L:=(ContinuousLinearMap.compL ℝ X Y ℝ).flip (fderiv ℝ G x)
    apply L.continuous.measurable.comp
    have mp:Measurable (fun a:Fin s→X=>G (T i (a i))):=mg.comp ((mt i).comp (measurable_pi_apply i))
    cases q:arm i with
    | dot=>exact (innerSL ℝ (E:=Y):Y→L[ℝ](Y→L[ℝ]ℝ)).continuous.measurable.comp mp
    | square Q J hom zero an hd=>
      have mj:Measurable J:=measurable_of_continuousOn_compl_singleton 0 (fun y hy=>(an y hy).continuousAt.continuousWithinAt)
      exact mj.comp (measurable_const.sub mp)
  exact (pack (E:=X) s).continuous.measurable.comp (measurable_pi_lambda _ each)
#print axioms mout
#print axioms mpins
#print axioms matrix_section
end ConditionalPowers.OriginalMixedStarMaps
