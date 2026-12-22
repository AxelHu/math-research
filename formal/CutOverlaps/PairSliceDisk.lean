import CutOverlaps.PairSliceFactor
import CutOverlaps.PairMetricCoding

/-! Apply the factor calculation in a fixed ambient Euclidean space.
The two clocks use exactly the same contractions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Slice
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {V : Plane K}

def projectDisk (V : Plane K) (x : Disk K) : Disk K := by
  refine ⟨perpendicular V x.val,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (Vᗮ.norm_starProjection_apply_le x.val).trans (by
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.property)

theorem projectDisk_measurable (V : Plane K) : Measurable (projectDisk V) :=
  ((perpendicular V).continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem projectDisk_point (v : invariant s V) (x : Path A) :
    projectDisk V (point r norm x) = point r (normalized norm V) x :=
  Subtype.ext (projected_code r norm v x)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem dimension_eq {T : Finset (Axis K)} (h : detects T) :
    (metric_data r norm p h).dimension = dim r norm p := by
  let d := metric_data r norm p h
  have measure : Ball.Hausdorff (Natural.image r norm p) d.dimension :=
    d.hausdorff (Natural.measurable r norm) (fun _ _ => rfl)
  exact (ENNReal.ofReal_eq_ofReal_iff d.nonnegative (nn r norm p)).mp
    (measure.lower.symm.trans (dim_spec r norm p).lower)

/-- The two clocks agree before passing to the selected dimension of each law. -/
private theorem difference_eq {T : Finset (Axis K)} (h : detects T) (V : Plane K) :
    (metric_data r norm p h).sliceDimension (metric_data r (normalized norm V) p h) =
      dim r norm p - dim r (normalized norm V) p := by
  exact (sub_div _ _ (Natural.chi p s)).trans
    (congrArg₂ (fun x y : ℝ => x - y) (dimension_eq r norm p h)
      (dimension_eq r (normalized norm V) p h))

theorem conditional_code (v : invariant s V) :
    ∀ᵐ z ∂p.law.map (point r (normalized norm V)),
      Ball.Hausdorff ((posterior p.law (point r (normalized norm V)) z).map
        (Natural.code r norm)) (dim r norm p - dim r (normalized norm V) p) := by
  obtain ⟨T,h⟩ := finite_directions K
  let d := metric_data r norm p h
  let e := metric_data r (normalized norm V) p h
  rw [←difference_eq r norm p h V]
  exact d.conditional e (projectDisk V) (projectDisk_measurable V)
    (projectDisk_point r norm v) (Natural.measurable r norm) (fun _ _ => rfl)

theorem difference_nonneg (v : invariant s V) :
    0 ≤ dim r norm p - dim r (normalized norm V) p := by
  letI := prob r norm p
  exact sub_nonneg.mpr (decreases (nn r norm p) (dim_spec r norm p) (projected_dim r norm p v))


end CutOverlaps.Dictionary.MetricCode
