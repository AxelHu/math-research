import ConditionalPowers.FibreMeasure
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic
noncomputable section
open MeasureTheory ProbabilityTheory Filter Metric Set Function Topology
open scoped ProbabilityTheory
namespace ConditionalPowers.OriginalGraphRelabel
open FibreMeasure
/-- A measurable relabeling of the observations preserves the actual posterior, not merely the fibre set. -/
theorem output {X U V:Type*} [MeasurableSpace X] [Nonempty X] [StandardBorelSpace X]
    [MeasurableSpace U] [MeasurableSpace V] (μ:Measure X) [IsFiniteMeasure μ] (f:X→U) (mf:Measurable f) (e:U≃ᵐV):
    ∀ᵐ v ∂μ.map (e ∘ f),condDistrib id (e ∘ f) μ v=condDistrib id f μ (e.symm v):=by
  let K:Kernel V X:=(condDistrib id f μ).comap e.symm e.symm.measurable
  suffices h:condDistrib id (e ∘ f) μ=ᵐ[μ.map (e ∘ f)] K from h
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (e.measurable.comp mf) measurable_id
  apply Measure.ext_prod
  intro A B hm hn
  rw [Measure.map_apply ((e.measurable.comp mf).prodMk measurable_id) (hm.prod hn),mk_preimage_prod,
    Measure.compProd_apply_prod hm hn,setLIntegral_map hm (Kernel.measurable_coe K hn) (e.measurable.comp mf)]
  simp only [K,Kernel.comap_apply,comp_apply,MeasurableEquiv.symm_apply_apply]
  exact (setLIntegral_preimage_condDistrib (μ:=μ) mf measurable_id.aemeasurable hn (e.measurable hm)).symm
/-- The source coordinate relabelings in graph induction are isometries for the sup product metric. -/
theorem exact_iso {X Y:Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (μ:Measure X) (e:X≃ᵐY) (h:Isometry e) {a:ℝ} (ed:exactLocal μ a):exactLocal (μ.map e) a:=by
  rw [exactLocal,e.measurableEmbedding.ae_map_iff]
  filter_upwards [ed] with x hx
  apply hx.congr
  intro r
  have pre:e ⁻¹' ball (e x) r=ball x r:=by ext y;change dist (e y) (e x)<r ↔ dist y x<r;rw [h.dist_eq]
  rw [localSlope,localSlope,measureReal_def,measureReal_def,e.map_apply,pre]
#print axioms output
#print axioms exact_iso
end ConditionalPowers.OriginalGraphRelabel
