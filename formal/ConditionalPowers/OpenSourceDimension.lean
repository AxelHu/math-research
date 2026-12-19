import ConditionalPowers.FibreMeasure
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric Filter Topology
namespace ConditionalPowers.OpenSourceDimension
open FibreMeasure
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- On an open restriction of the source we have literal equality of the
two ball masses at all sufficiently small positive radii, not just a bound
between the Hausdorff dimensions of their supports. -/
theorem restrict_open (μ : Measure X) [IsFiniteMeasure μ] {O : Set X} (hO : IsOpen O) {t : ℝ}
    (he : exactLocal μ t) : exactLocal (μ.restrict O) t := by
  have h := (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s:=O) (μ:=μ))) he
  filter_upwards [h,ae_restrict_mem hO.measurableSet] with x hx hxO
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
  apply hx.congr'
  filter_upwards [(gt_mem_nhds hδ : Iio δ∈𝓝 (0:ℝ)).filter_mono nhdsWithin_le_nhds] with r hr
  have hs : ball x r ⊆ O := (ball_subset_ball (show r≤δ from hr.le)).trans hball
  simp only [localSlope,measureReal_def,Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr hs]
end ConditionalPowers.OpenSourceDimension
