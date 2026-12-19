import ConditionalPowers.OriginalGraphSourceChart
import ConditionalPowers.OriginalGraphRelabel
import ConditionalPowers.OriginalGraphProductExact
import ConditionalPowers.OriginalGraphEmpty
import Mathlib.Tactic
noncomputable section
open MeasureTheory
namespace ConditionalPowers.OriginalGraphConfigurations
open FibreMeasure
variable {E:Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
/-- Exact dimension of the independent configurations in the paper, including zero pins and zero free vertices. -/
theorem exact (μ:Measure E) [IsProbabilityMeasure μ] {t:ℝ} (et:exactLocal μ t) (n:ℕ):
    exactLocal (Measure.pi (fun _:Fin n=>μ)) ((n:ℝ)*t):=by
  induction n with
  | zero => simpa using OriginalGraphEmpty.zero_dimension (Measure.pi (fun _:Fin 0=>μ))
  | succ n ih =>
    have p:=OriginalGraphProductExact.product _ _ ih et
    have h:=OriginalGraphRelabel.exact_iso _ (OriginalGraphSourceChart.chart n) (OriginalGraphSourceChart.isometry n) p
    rw [(OriginalGraphSourceChart.law n μ).map_eq] at h
    convert h using 1;push_cast;ring
#print axioms exact
end ConditionalPowers.OriginalGraphConfigurations
