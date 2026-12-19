import ConditionalPowers.OriginalStarMotion
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalStarRows
open OriginalStarMotion
variable {X U:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
def row {s:ℕ} (P:X→L[ℝ]V s) (i:Fin s):Module.Dual ℝ X:=
  ((LinearMap.proj i).comp (EuclideanSpace.equiv (Fin s) ℝ).toLinearMap).comp P.toLinearMap
/-- The manuscript's 'some derivative lies outside row(P)' gives the
isolated true-kernel witness; row(P) is the range of its dual linear map.
Rows belonging to other pins are constant along that pin's variation. -/
theorem motion {s:ℕ} (P:X→L[ℝ]V s) (D:U→L[ℝ](X→L[ℝ]V s))
    (vary:∀ i:Fin s,∃ z:U,row (D z) i∉P.toLinearMap.dualMap.range ∧
      ∀ j:Fin s,j≠i → row (D z) j=0):isolated P D:=by
  intro i
  obtain ⟨z,hn,hz⟩:=vary i
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator] at hn
  push Not at hn
  obtain ⟨w,hw,hh⟩:=hn
  refine ⟨z,w,hw,row (D z) i w,hh,?_⟩
  ext j
  rw [EuclideanSpace.basisFun_apply]
  by_cases he:j=i
  · subst j;simp [row]
  · have e:row (D z) j w=0:=congrArg (fun f:Module.Dual ℝ X=>f w) (hz j he)
    change D z w j=_ at e
    simpa only [PiLp.smul_apply,PiLp.single_apply,if_neg he,smul_zero] using e
#print axioms motion
end ConditionalPowers.OriginalStarRows
