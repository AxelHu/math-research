import CutOverlaps.PairMetricExact
import CutOverlaps.PairMetricLoss

/-! For an invariant kernel, projecting only the translations gives
the projected law in the original ambient space. The ratios and
orthogonal maps have not changed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {V : Plane K}

def offsets (c : A → Space K) (V : Plane K) (a : A) := perpendicular V (c a)

include norm in
theorem normalized (V : Plane K) : Layout.normalized s (offsets c V) := by
  intro a
  exact (add_le_add (Vᗮ.norm_starProjection_apply_le (c a)) le_rfl).trans (norm a)

theorem linear_map (inv : invariant s V) (a : A) (x : Space K) :
    perpendicular V ((s a).act x) = (s a).act (perpendicular V x) := by
  rw [RatioMark.act_unitary,map_smul,rotate_plane _ _ (inv a),RatioMark.act_unitary]

theorem affine_map (inv : invariant s V) (a : A) (x : Space K) :
    perpendicular V (Affine.letter (RatioMark.linear s) c a x) =
      Affine.letter (RatioMark.linear s) (offsets c V) a (perpendicular V x) := by
  change perpendicular V (c a + (s a).act x) = _
  rw [map_add,linear_map inv]
  rfl

theorem affine_prefix (inv : invariant s V) (n : ℕ) (w : Path A) (x : Space K) :
    perpendicular V (multiply (Affine.letter (RatioMark.linear s) c) n w x) =
      multiply (Affine.letter (RatioMark.linear s) (offsets c V)) n w (perpendicular V x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change perpendicular V (multiply (Affine.letter (RatioMark.linear s) c) n w
      (Affine.letter (RatioMark.linear s) c (w n) x)) =
        multiply (Affine.letter (RatioMark.linear s) (offsets c V)) n w
          (Affine.letter (RatioMark.linear s) (offsets c V) (w n) (perpendicular V x))
    rw [ih,affine_map inv]

theorem projected_code (inv : invariant s V) (w : Path A) :
    perpendicular V (Natural.code r norm w) = Natural.code r (normalized norm V) w := by
  apply tendsto_nhds_unique ((perpendicular V).continuous.continuousAt.tendsto.comp
    (Natural.tends r norm w))
  apply (Natural.tends r (normalized norm V) w).congr
  intro n
  simp only [Function.comp_apply,Natural.B,Affine.point,affine_prefix inv,map_zero]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem projected_law (inv : invariant s V) :
    (Natural.image r norm p).map (perpendicular V) = Natural.image r (normalized norm V) p := by
  rw [Natural.image,Measure.map_map (perpendicular V).continuous.measurable
    (Natural.measurable r norm),Natural.image]
  exact congrArg p.law.map (funext (projected_code r norm inv))

def dim := (exact_dimension r norm p).choose

theorem dim_spec : Ball.Hausdorff (Natural.image r norm p) (dim r norm p) :=
  (exact_dimension r norm p).choose_spec.1

theorem nn : 0 ≤ dim r norm p := (exact_dimension r norm p).choose_spec.2.1

theorem cap : dim r norm p ≤ Fintype.card K := (exact_dimension r norm p).choose_spec.2.2

theorem projected_dim (inv : invariant s V) :
    Ball.Hausdorff ((Natural.image r norm p).map (perpendicular V))
      (dim r (normalized norm V) p) := by
  rw [projected_law r norm p inv]
  exact dim_spec r _ p

theorem loss (inv : invariant s V) :
    dim r norm p ≤ (finrank ℝ V : ℝ) + dim r (normalized norm V) p :=
  dimension_loss r norm p V (dim_spec r norm p).pointwise (projected_dim r norm p inv).pointwise

end CutOverlaps.Dictionary.MetricCode
