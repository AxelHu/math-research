import CutOverlaps.PairSliceBalls
import CutOverlaps.PairSliceGrid
import CutOverlaps.PairSliceEmbedding

/-! Dimension conservation for a measurable factor of two coded
metric systems. Equality of the clocks is required only to write
the result as the difference of the dimensions. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Information Angles Slice

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
    (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

variable {Y J : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {g : A → Action Y} {t : Presentation g J} (e : ScaleData t p)

variable [CompactSpace Y] [BorelSpace Y] [Fintype J]

theorem conditional (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x)
    {B : Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    {u : Path A → B} (mu : Measurable u)
    (iso : ∀ x y, dist (u x) (u y) = dist (s.point x) (s.point y)) :
    ∀ᵐ z ∂p.law.map t.point,
      Ball.Hausdorff ((posterior p.law t.point z).map u) (d.sliceDimension e) := by
  have nn : 0 ≤ d.sliceDimension e :=
    div_nonneg (d.excess_nonneg e ψ mψ factor) d.positive.le
  filter_upwards [d.slice_grid e ψ mψ factor] with z grid
  exact s.of_grid_rate _ d.meas mu iso nn grid

theorem difference (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x)
    (clock : d.χ = e.χ) :
    ∀ᵐ z ∂p.law.map t.point,
      Ball.Hausdorff ((posterior p.law t.point z).map s.point)
        (d.dimension - e.dimension) := by
  have eq : d.sliceDimension e = d.dimension - e.dimension := by
    rw [sliceDimension,sub_div,dimension,dimension,clock]
  rw [←eq]
  exact d.conditional e ψ mψ factor d.meas (fun _ _ => rfl)


end CutOverlaps.Phase.ScaleData
