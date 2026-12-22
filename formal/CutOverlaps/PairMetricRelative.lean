import CutOverlaps.PairMetricQuotient

/-! Sharp two-stage loss. If T ≤ W, precisely dim W - dim T
directions must be discarded after the first projection. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {T W : Plane K}

theorem second_projection (incl : T ≤ W) (x : Space K) :
    perpendicular (Tᗮ ⊓ W) (perpendicular T x) = perpendicular W x := by
  have h : perpendicular T x - perpendicular W x ∈ (Tᗮ ⊓ W : Plane K) := by
    refine ⟨Tᗮ.sub_mem (Tᗮ.starProjection_apply_mem x)
      (Submodule.orthogonal_le incl (Wᗮ.starProjection_apply_mem x)),?_⟩
    apply (kernel W _).mp
    rw [map_sub,perpendicular_right incl,perpendicular_right le_rfl,sub_self]
  have e := kills _ h
  rwa [map_sub,sub_eq_zero,perpendicular_left inf_le_right] at e

theorem rank_relative (incl : T ≤ W) :
    (finrank ℝ ↥(Tᗮ ⊓ W) : ℝ) = (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq T (Tᗮ ⊓ W)
  rw [←sup_inf_assoc_of_le _ incl,Submodule.sup_orthogonal_of_hasOrthogonalProjection,
    top_inf_eq,←inf_assoc,T.inf_orthogonal_eq_bot,bot_inf_eq,finrank_bot,add_zero] at e
  rw [e,Nat.cast_add]
  ring

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem projected_twice (incl : T ≤ W) (v : invariant s T) (w : invariant s W) :
    (Natural.image r (normalized norm T) p).map (perpendicular (Tᗮ ⊓ W)) =
      Natural.image r (normalized norm W) p := by
  rw [←projected_law r norm p v,←projected_law r norm p w,
    Measure.map_map (perpendicular _).continuous.measurable (perpendicular _).continuous.measurable]
  exact congrArg (Natural.image r norm p).map (funext (second_projection incl))

theorem loss_relative (incl : T ≤ W) (v : invariant s T) (w : invariant s W) :
    dim r (normalized norm T) p ≤
      (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) + dim r (normalized norm W) p := by
  rw [←rank_relative incl]
  apply dimension_loss r (normalized norm T) p _ (dim_spec r _ p).pointwise
  rw [projected_twice r norm p incl v w]
  exact (dim_spec r _ p).pointwise


end CutOverlaps.Dictionary.MetricCode
