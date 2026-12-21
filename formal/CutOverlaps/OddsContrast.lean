import CutOverlaps.OddsLaw

/-! At fixed total s the event U at most t agrees with
the reflected second input at most t minus s. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Dictionary.Odds
open Cells Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (C : Set Ω) (U V : Ω → ℝ) (t : ℝ)

theorem bound :
    entropy μ C (test {x | U x ≤ t}) (label fun x => U x + V x) ≤
      4*(∫ x in C, forecast μ C U V t x ∂μ) := by
  let Y := label fun x => U x + V x
  have meas := (Set.toFinite C).measurableSet
  rw [entropy,Y.integral_sum μ meas (score_integrable μ _ _ _),
    Y.integral_sum μ meas Integrable.of_finite,Finset.mul_sum]
  refine Finset.sum_le_sum fun B hb => ?_
  obtain ⟨y,hy⟩ := Y.represented hb
  have sum (x) (hx : x ∈ B) : U x + V x = U y + V y := by
    rw [←hy] at hx
    exact hx
  refine payment μ C {x | U x ≤ t} Y hb {x | (-V) x ≤ t-(U y+V y)} ?_ _ ?_
  · intro x hx
    simp only [mem_setOf_eq,Pi.neg_apply]
    constructor <;> intro h <;> linarith only [sum x hx,h]
  intro x hx
  rw [forecast,sum x hx,cdf_yes,cdf_yes]
  rfl

end CutOverlaps.Dictionary.Odds
