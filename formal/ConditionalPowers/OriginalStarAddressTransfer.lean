import Mathlib.MeasureTheory.Measure.Prod
import ConditionalPowers.OriginalStarSourceCoordinates
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalStarAddressTransfer
open OriginalStarSourceCoordinates OriginalStarMotion
variable {B C F H Z:Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [MeasurableSpace C] [BorelSpace C]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [MeasurableSpace Z]
set_option maxHeartbeats 800000 in
/-- Actual restricted address measure, nonlinear tests in true geometric coordinates, and distinct linear Hilbert regroupings of central and pin products. -/
theorem address {s:ℕ} (A:B≃L[ℝ]H) (e:C≃L[ℝ]F) (ν:Measure B) [IsFiniteMeasure ν] (μ:Measure Z) [IsFiniteMeasure μ]
    (E:Z→C) (mE:Measurable E) (O:Set F) (mO:MeasurableSet O) (f:H→F→V s) (P:H×F→F→L[ℝ]V s)
    (D:H×F→H→L[ℝ](F→L[ℝ]V s)) (dim:(C→L[ℝ](Fin s→ℝ))→ℝ) (joint:(C→L[ℝ](Option (Fin s)→ℝ))→ℝ)
    (generic:∀ᵐ v ∂(ν.map A).prod (((μ.map E).map e).restrict O), At (ContinuousLinearEquiv.refl ℝ F) f P D
      (fun M=>dim (M.comp e.toContinuousLinearMap)) (fun M=>joint (M.comp e.toContinuousLinearMap)) v):
    ∀ᵐ q ∂ν.prod (μ.restrict (E ⁻¹' (e ⁻¹' O))),At e (fun b x=>f (A b) (e x)) (fun z=>P (A z.1,e z.2))
      (fun z=>(D (A z.1,e z.2)).comp A.toContinuousLinearMap) dim joint (q.1,E q.2):=by
  have hm:Measurable (e ∘ E):=e.continuous.measurable.comp mE
  rw [Measure.map_map e.continuous.measurable mE,Measure.restrict_map hm mO,Measure.map_prod_map _ _ A.continuous.measurable hm] at generic
  have down:=ae_of_ae_map (A.continuous.measurable.prodMap hm).aemeasurable generic
  exact down.mono fun q h=>transport A e f P D dim joint (q.1,E q.2) h
#print axioms address
end ConditionalPowers.OriginalStarAddressTransfer
