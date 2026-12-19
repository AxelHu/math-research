import ConditionalPowers.OriginalWordCost
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic
noncomputable section
open MeasureTheory
namespace ConditionalPowers.OriginalParameterMeasurability
theorem joint {U X' Z' V':Type*}
    [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [MeasurableSpace Z'] [BorelSpace Z'] [SecondCountableTopology Z']
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] [MeasurableSpace V'] [BorelSpace V'] [MeasurableSpace X']
    (A:U→Z'→L[ℝ]V') (ha:Continuous A) (G:X'→Z') (hg:Measurable G):
    Measurable (fun z:U×X'=>A z.1 (G z.2)):=by
  have ev : Continuous (fun p:U×Z'=>A p.1 p.2) := (ha.comp continuous_fst).clm_apply continuous_snd
  have pair : Measurable (fun z:U×X'=>(z.1,G z.2)) := measurable_fst.prodMk (hg.comp measurable_snd)
  exact ev.measurable.comp pair

#print axioms joint
end ConditionalPowers.OriginalParameterMeasurability
