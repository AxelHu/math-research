import ConditionalPowers.OriginalSourceMembers
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalReturnCarrier
open OriginalSourceFamilies RealStopGeometry BernoulliPrepend TransferStops
variable {F Y:Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
   [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
def unit (B:Member F):Member F:={B with weight:=1,positive:=zero_lt_one}
def placed (B:Member F):Addr B.base.A→F:=B.move ∘ B.base.e ∘ eval B.base.E
omit [MeasurableSpace F] [BorelSpace F] in
theorem continuous_placed (B:Member F):Continuous (placed B):=B.move.continuous.comp (B.base.e.continuous.comp B.base.continuous)
/-- Actual compact image and its law, not additional hypotheses on probabilities or conditional fibres. A return map only has to carry the coded attractor into the open domain. -/
theorem actual (B:Member F) {O:Set F} (ou:IsOpen O) {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (inside:∀ z,placed B z∈O):
    let C:=range (G ∘ placed B)
    IsCompact C ∧ IsProbabilityMeasure ((unit B).law O G) ∧ (∀ᵐ x ∂(unit B).law O G,x∈C):=by
  intro C
  have cc:Continuous (G ∘ placed B):=continuous_iff_continuousAt.mpr fun x=>(an _ (inside x)).continuousAt.comp (continuous_placed B).continuousAt
  have compact:IsCompact C:=isCompact_range cc
  have all:∀ᵐ x ∂B.base.raw,x∈B.base.e ⁻¹' (B.move ⁻¹' O):=by
    apply (ae_map_iff B.base.continuous.measurable.aemeasurable ((ou.preimage B.move.continuous).preimage B.base.e.continuous).measurableSet).2
    exact Eventually.of_forall inside
  have eq:(unit B).law O G=(addressLaw B.base.p).map (G ∘ placed B):=by
    rw [(unit B).law_eq ou mg];change (1:ℝ≥0∞) • (B.base.raw.restrict (B.base.e ⁻¹' (B.move ⁻¹' O))).map ((G ∘ B.move) ∘ B.base.e)=_
    rw [one_smul,Measure.restrict_eq_self_of_ae_mem all,Base.raw,Measure.map_map ((mg.comp B.move.measurable).comp B.base.e.continuous.measurable) B.base.continuous.measurable]
    rfl
  refine ⟨compact,?_,?_⟩
  · rw [eq];exact Measure.isProbabilityMeasure_map cc.measurable.aemeasurable
  · rw [eq];exact ae_map_mem_range (G ∘ placed B) compact.isClosed.measurableSet _
#print axioms actual
end ConditionalPowers.OriginalReturnCarrier
