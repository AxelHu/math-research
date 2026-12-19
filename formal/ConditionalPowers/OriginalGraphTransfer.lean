import ConditionalPowers.OriginalGraphRelabel
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Function Topology
open scoped ProbabilityTheory
namespace ConditionalPowers.OriginalGraphTransfer
open FibreMeasure
variable {X Y U V:Type*} [MetricSpace X] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MetricSpace Y] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [BorelSpace Y] [MeasurableSpace U] [MeasurableSpace V]
/-- Relabel both the vertex configurations and the edge outputs, retaining the SAME actual joint probability law. -/
theorem exact (μ:Measure X) [IsFiniteMeasure μ] (F:X→U) (mF:Measurable F) (e:X≃ᵐY) (iso:Isometry e) (q:U≃ᵐV) {a:ℝ}
    (ed:∀ᵐ u ∂μ.map F,exactLocal (condDistrib id F μ u) a):
    let G:=q ∘ F ∘ e.symm
    ∀ᵐ v ∂(μ.map e).map G,exactLocal (condDistrib id G (μ.map e) v) a:=by
  classical
  intro G
  let f:=F ∘ e.symm
  have mf:Measurable f:=mF.comp e.symm.measurable
  have fe:f ∘ e=F:=by funext x;simp [f]
  have law:(μ.map e).map f=μ.map F:=by rw [Measure.map_map mf e.measurable,fe]
  have tau:=condDistrib_map (ν:=μ) (f:=e) (X:=f) (Y:=id) mf.aemeasurable measurable_id.aemeasurable e.measurable.aemeasurable
  rw [fe] at tau
  have cv:=condDistrib_comp (mβ:=inferInstance) (μ:=μ) F (Y:=id) measurable_id.aemeasurable e.measurable
  have ed':∀ᵐ u ∂(μ.map e).map f,exactLocal (condDistrib id f (μ.map e) u) a:=by
    rw [law]
    filter_upwards [ed,tau,cv] with u old t c
    rw [t,show id ∘ e=e from rfl,←show e ∘ id=e from rfl,c,Kernel.map_apply _ e.measurable]
    exact OriginalGraphRelabel.exact_iso _ e iso old
  have reb:=OriginalGraphRelabel.output (μ.map e) f mf q
  have incl:∀ᵐ v ∂((μ.map e).map f).map q,exactLocal (condDistrib id f (μ.map e) (q.symm v)) a:=by
    rw [q.measurableEmbedding.ae_map_iff];simpa using ed'
  rw [Measure.map_map q.measurable mf] at incl
  filter_upwards [reb,incl] with v hv ev
  rw [hv];exact ev
#print axioms exact
end ConditionalPowers.OriginalGraphTransfer
