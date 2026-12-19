import ConditionalPowers.FibreMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
noncomputable section
open MeasureTheory Metric Filter Set Topology
namespace ConditionalPowers.OriginalGraphProductExact
open FibreMeasure
variable {X Y:Type*} [MetricSpace X] [MeasurableSpace X] [SecondCountableTopology X]
   [MetricSpace Y] [MeasurableSpace Y] [SecondCountableTopology Y]
/-- In the actual product metric balls are products of balls. Consequently the local dimensions of independent old and new configurations add. -/
theorem product (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν] {a b:ℝ} (h:exactLocal μ a) (k:exactLocal ν b):exactLocal (μ.prod ν) (a+b):=by
  have h₁:=Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=ν) |>.tendsto_ae
  have h₂:=Measure.quasiMeasurePreserving_snd (μ:=μ) (ν:=ν) |>.tendsto_ae
  filter_upwards [h₁.eventually (h.and (Measure.support_mem_ae (μ:=μ))), h₂.eventually (k.and (Measure.support_mem_ae (μ:=ν)))] with z hμ hν
  apply (hμ.1.add hν.1).congr'
  filter_upwards [show ∀ᶠ r:ℝ in 𝓝[>] 0,0<r from self_mem_nhdsWithin] with r hr
  obtain ⟨x,y⟩:=z
  have hp:0<μ.real (ball x r):=ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hμ.2 _ (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  have hq:0<ν.real (ball y r):=ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hν.2 _ (ball_mem_nhds _ hr)).ne' (measure_ne_top _ _)
  rw [localSlope,localSlope,localSlope,←ball_prod_same,measureReal_prod_prod,Real.log_mul hp.ne' hq.ne',add_div]
#print axioms product
end ConditionalPowers.OriginalGraphProductExact
