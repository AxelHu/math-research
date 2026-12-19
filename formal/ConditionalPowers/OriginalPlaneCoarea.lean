import ConditionalPowers.Coarea
import ConditionalPowers.TorusCell
import Mathlib.Tactic
noncomputable section
open Set MeasureTheory Function Filter
open scoped ENNReal
namespace ConditionalPowers.OriginalPlaneCoarea
variable {X E:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
/-- Output volume and the essential supremum are intrinsic to the actual
plane, even when its dimension is presented by a separate integer. -/
theorem upper {k:ℕ} (rank:Module.finrank ℝ E=k) (Y:Set X) (f:X→E) (hf:LocallyLipschitzOn Y f):
    essSup (fun y=>dimH (Y∩f ⁻¹' {y})) (volume:Measure E)≤dimH Y-k:=by
  let b:OrthonormalBasis (Fin k) ℝ E:=(stdOrthonormalBasis ℝ E).reindex (finCongr rank)
  let L:E≃L[ℝ](Fin k→ℝ):=b.toBasis.equivFun.toContinuousLinearEquiv
  let e:=L.toHomeomorph.toMeasurableEquiv
  have mp:MeasurePreserving e (volume:Measure E) volume:=TorusCell.coord_measurePreserving b
  have lip:LocallyLipschitzOn Y (e ∘ f):=by
    intro x hx;obtain ⟨K,U,nb,loc⟩:=hf hx
    exact ⟨_,U,nb,L.toContinuousLinearMap.lipschitz.comp_lipschitzOnWith loc⟩
  have ae:=mp.quasiMeasurePreserving.ae (Coarea.dimH_fibre_locally lip)
  apply essSup_le_of_ae_le _
  filter_upwards [ae] with y hy
  have eq:Coarea.fibre Y (e ∘ f) (e y)=Y∩ f ⁻¹' {y}:=by ext x;simp [Coarea.fibre]
  rwa [eq] at hy
#print axioms upper
end ConditionalPowers.OriginalPlaneCoarea
