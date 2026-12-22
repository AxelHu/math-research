import CutOverlaps.PairMetricFibreCost
import CutOverlaps.QuotientPlane

/-! Joint coordinates determine the full coded point at the same
precision up to a single fixed enlargement. No invariance of the
projection plane is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (V : Plane K)

abbrev Axes {K : Type*} [Fintype K] (V : Plane K) := Fin (finrank ℝ V)

def coordinates (z : Space K) : Space (Axes V) :=
  (stdOrthonormalBasis ℝ V).repr (V.orthogonalProjection z)

theorem coordinate_limit (z : Space K) (i : Axes V) : |coordinates V z i| ≤ ‖z‖ := by
  apply (PiLp.norm_apply_le (coordinates V z) i).trans
  rw [coordinates,LinearIsometryEquiv.norm_map]
  exact V.norm_orthogonalProjection_apply_le z

theorem split_distance (x y : Space K) :
    dist x y ≤ dist (perpendicular V x) (perpendicular V y) +
      dist (coordinates V x) (coordinates V y) := by
  rw [coordinates,coordinates,(stdOrthonormalBasis ℝ V).repr.isometry.dist_eq]
  have h := dist_add_add_le (perpendicular V x) (V.starProjection x)
    (perpendicular V y) (V.starProjection y)
  rw [split_plane,split_plane] at h
  exact h

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

def fibre : Raster (Path A) (Axes V) where
  value x i := coordinates V (Natural.code r norm x) i
  meas i := by
    have C : Continuous (coordinates V) :=
      (stdOrthonormalBasis ℝ V).repr.continuous.comp V.orthogonalProjection.continuous
    exact (by fun_prop : Measurable (fun z : Space (Axes V) => z i)).comp
      (C.measurable.comp (Natural.measurable r norm))
  bound := ⟨1,fun x i => (coordinate_limit V _ i).trans (code_bound r norm x)⟩

theorem fibre_small (x : Path A) (i : Axes V) : |(fibre r norm V).value x i| ≤ 1 :=
  (coordinate_limit V _ i).trans (code_bound r norm x)

def radius (V : Plane K) := 2 * extent K + extent (Axes V) + 1

theorem radius_pos : 0 < radius V := by
  have a := extent_nn K
  have b := extent_nn (Axes V)
  unfold radius
  positivity

theorem recover {k : ℕ} (x y : Path A)
    (h : y ∈ (((transverse r norm (perpendicular V)).cells k (2*1) Finset.univ).pair
      ((fibre r norm V).cells k 1 Finset.univ)).atPoint x) :
    dist (Natural.code r norm y) (Natural.code r norm x) ≤ radius V * period k := by
  have proj := transverse_near r norm (by norm_num : (0:ℝ) < 2*1) h.1
  have inside : dist (coordinates V (Natural.code r norm y))
      (coordinates V (Natural.code r norm x)) ≤ extent (Axes V) * (1 * period k) :=
    extent_bound (mul_nonneg zero_le_one (period_pos _).le) fun i =>
      (fibre r norm V).close one_pos h.2 i (Finset.mem_univ _)
  unfold shadow at proj
  apply (split_distance V _ _).trans
  unfold radius
  linarith only [proj,inside,period_pos k]

end CutOverlaps.Dictionary.MetricCode
