import CutOverlaps.LineBalls
import Mathlib.MeasureTheory.Measure.Support

/-! Exact dimensionality and both Hausdorff statements transfer
along a bi-Lipschitz change on the coded points. We need no
assumption of full support or separation. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open Phase

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]

omit [BorelSpace X] in
theorem ball_pos (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ n, 0 < μ.real (Metric.ball x (period n)) := by
  have live : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  filter_upwards [live] with x hx n
  have pos := (Measure.mem_support_iff_forall x).mp hx _
    (Metric.ball_mem_nhds x (period_pos n))
  exact ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)

theorem hausdorff_of_exact (μ : Measure X) [IsProbabilityMeasure μ]
    {D : ℝ} (nn : 0 ≤ D) (dim : Ball.Exact μ D) : Ball.Hausdorff μ D := by
  apply Ball.hausdorff μ nn
  filter_upwards [ball_pos μ,dim] with x live lim
  refine ⟨live,?_⟩
  simpa only [one_mul] using Line.scale_limit
    (F := fun r => μ.real (Metric.ball x r)) zero_lt_one lim

theorem transport {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {u : S → X} {v : S → Y} (mu : Measurable u) (mv : Measurable v)
    {C : ℝ} (pc : 0 < C)
    (upper : ∀ x y, dist (v y) (v x) ≤ C * dist (u y) (u x))
    (lower : ∀ x y, dist (u y) (u x) ≤ C * dist (v y) (v x))
    {D : ℝ} (nn : 0 ≤ D) (dim : Ball.Exact (μ.map u) D) :
    Ball.Hausdorff (μ.map v) D := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) mv.aemeasurable
  have mp : MeasurePreserving u μ (μ.map u) := ⟨mu,rfl⟩
  exact hausdorff_of_exact _ nn (Line.transport mu mv pc upper lower
    (mp.quasiMeasurePreserving.ae (ball_pos _)) nn dim)

end CutOverlaps.Curve