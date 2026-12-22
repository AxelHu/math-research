import CutOverlaps.PairMetricGrid
import CutOverlaps.MeasureDimension

/-! Exact dimensionality on the original ambient space. Only the
metric on coded points needs to agree with the compact model. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
namespace CutOverlaps.Phase

open Components Cells Information Angles
variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}

namespace ScaleData

variable (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

theorem hausdorff {u : Path A → Y} (meas : Measurable u)
    (iso : ∀ x y, dist (u x) (u y) = dist (s.point x) (s.point y)) :
    Ball.Hausdorff (p.law.map u) d.dimension := by
  letI := Measure.isProbabilityMeasure_map (μ := p.law) meas.aemeasurable
  have mass (w : Path A) (n : ℕ) :
      (p.law.map u).real (Metric.ball (u w) (period n)) = p.law.real (s.nearBall w n) := by
    rw [measureReal_def,Measure.map_apply meas Metric.isOpen_ball.measurableSet]
    have eq : u ⁻¹' Metric.ball (u w) (period n) = s.nearBall w n := by
      ext x
      simp only [mem_preimage,Metric.mem_ball,iso,Presentation.nearBall]
    rw [eq]
    rfl
  apply Ball.hausdorff _ d.nonnegative
  have h := Ball.measurable_dyadic (p.law.map u) d.dimension
  apply (ae_map_iff (μ := p.law) meas.aemeasurable h).mpr
  filter_upwards [lives s p,d.dyadic_balls] with w hw lim
  simp only [Ball.Dyadic,mass]
  exact ⟨hw,lim⟩

end ScaleData
end CutOverlaps.Phase
