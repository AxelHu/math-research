import ConditionalPowers.OriginalMixedUnsquare
import ConditionalPowers.OriginalMixedStarMaps
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Function
namespace ConditionalPowers.OriginalMixedStarExit
open OriginalMixedStarArms OriginalMixedStarMaps OriginalStarMotion OriginalMixedUnsquare FibreMeasure
/-- Transfer a genuine Euclidean list of squared and unsquared observations to the original finite coordinate list. The Haar comparison is volume preserving; the subsequent unsquaring does not need a lower bound on a length. -/
theorem exitLaw {s:ℕ} {X:Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ:Measure X) [IsFiniteMeasure μ] (mask:Fin s→Bool) (f:X→Fin s→ℝ) (mf:Measurable f)
    (positive:∀ x i,mask i=true → 0≤f x i) (g:X→V s) (mg:Measurable g) (eq:∀ x,WithLp.ofLp (g x)=polynomial mask (f x)) {d:ℝ}
    (ac:μ.map g≪volume) (ed:∀ᵐ v ∂μ.map g,exactLocal (condDistrib id g μ v) d):
    μ.map f≪volume ∧ ∀ᵐ u ∂μ.map f,exactLocal (condDistrib id f μ u) d:=by
  let e:(V s)≃ᵐ(Fin s→ℝ):=(MeasurableEquiv.toLp 2 (Fin s→ℝ)).symm
  have he:MeasurePreserving e:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin s)
  have same:e ∘ g=polynomial mask ∘ f:=funext eq
  apply OriginalMixedUnsquare.law μ mask f mf positive
  · rw [←same,←Measure.map_map e.measurable mg,←he.map_eq]
    apply Measure.AbsolutelyContinuous.mk;intro N mN
    simpa only [Measure.map_apply e.measurable mN] using (ac (s:=e ⁻¹' N))
  · rw [←same]
    have up:∀ᵐ v ∂μ.map (e ∘ g),exactLocal (condDistrib id g μ (e.symm v)) d:=by
      rw [←Measure.map_map e.measurable mg,e.measurableEmbedding.ae_map_iff]
      simpa using ed
    filter_upwards [OriginalGraphRelabel.output μ g mg e,up] with v h hv
    rwa [h]
#print axioms exitLaw
end ConditionalPowers.OriginalMixedStarExit
