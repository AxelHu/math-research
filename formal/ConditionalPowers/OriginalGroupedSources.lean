import ConditionalPowers.OriginalAddressGroups
import Mathlib.LinearAlgebra.Pi
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory
namespace ConditionalPowers.OriginalGroupedSources
open BernoulliPrepend RealStopGeometry
variable {I:Type*} [Fintype I] {J:I→Type*} [∀ i,Fintype (J i)]
    {T:∀ i,J i→Type*} [∀ i j,NormedAddCommGroup (T i j)] [∀ i j,NormedSpace ℝ (T i j)]
    {F:I→Type*} [∀ i,NormedAddCommGroup (F i)] [∀ i,NormedSpace ℝ (F i)]
def group (e:∀ i,(∀ j,T i j)≃L[ℝ]F i):(∀ q:Sigma J,T q.1 q.2)≃L[ℝ](∀ i,F i):=
  let E:(∀ q:Sigma J,T q.1 q.2)≃L[ℝ](∀ i j,T i j):={
    LinearEquiv.piCurry ℝ T with
    continuous_toFun:=continuous_pi fun i=>continuous_pi fun j=>continuous_apply (⟨i,j⟩:Sigma J)
    continuous_invFun:=continuous_pi fun q=>(continuous_apply q.2).comp (continuous_apply q.1)}
  E.trans (ContinuousLinearEquiv.piCongrRight e)
variable {A:∀ i,J i→Type*} [∀ i j,MeasurableSpace (A i j)]
    [∀ i j,MeasurableSpace (T i j)] [∀ i j,BorelSpace (T i j)] [∀ i j,SecondCountableTopology (T i j)]
    [∀ i,MeasurableSpace (F i)] [∀ i,BorelSpace (F i)]
/-- Arbitrary independent group-specific factor systems, not just identically distributed coordinates. Fubini and true Bernoulli marginal laws provide the original grouping equality required by the star theorem. -/
theorem law (p:∀ i j,Measure (A i j)) [∀ i j,IsProbabilityMeasure (p i j)]
    (code:∀ i j,(ℕ→A i j)→T i j) (hc:∀ i j,Measurable (code i j)) (e:∀ i,(∀ j,T i j)≃L[ℝ]F i):
    ((addressLaw (fun q:Sigma J=>p q.1 q.2)).map (eval (fun q:Sigma J=>code q.1 q.2))).map (group e)=
      Measure.pi (fun i=>((addressLaw (p i)).map (eval (code i))).map (e i)):=by
  let ν:=fun i j=>(Measure.infinitePi (fun _:ℕ=>p i j)).map (code i j)
  letI :∀ i j, IsProbabilityMeasure (ν i j):=fun i j=>Measure.isProbabilityMeasure_map (hc i j).aemeasurable
  let g:=fun (x:∀ i j,T i j) i=>e i (x i)
  have mg:Measurable g:=measurable_pi_lambda _ fun i=>(e i).continuous.measurable.comp (measurable_pi_apply i)
  change (Measure.map (group e) _)=_
  rw [OriginalAddressGroups.physical _ _ (fun q=>hc q.1 q.2)]
  have mid:(Measure.pi (fun q:Sigma J=>ν q.1 q.2)).map (MeasurableEquiv.piCurry T)=Measure.pi (fun i=>Measure.pi (ν i)):=by
    simp only [←Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_piCurry ν
  have map:⇑(group e)=g ∘ (MeasurableEquiv.piCurry T):=rfl
  rw [map,←Measure.map_map mg (MeasurableEquiv.piCurry T).measurable,mid]
  letI :∀ i,IsProbabilityMeasure ((Measure.pi (ν i)).map (e i)):=fun i=>Measure.isProbabilityMeasure_map (e i).continuous.measurable.aemeasurable
  rw [show (Measure.pi (fun i=>Measure.pi (ν i))).map g=Measure.pi (fun i=>(Measure.pi (ν i)).map (e i)) from
    Measure.pi_map_pi fun i=>(e i).continuous.measurable.aemeasurable]
  congr 1;funext i;rw [OriginalAddressGroups.physical (p i) (code i) (hc i)]
#print axioms law
end ConditionalPowers.OriginalGroupedSources
