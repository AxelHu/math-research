import CutOverlaps.PairMetricShadow

/-! The kernel of two successive orthogonal projections need not
be the sum of their kernels. Projecting once more along that sum
does discard both sets of directions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {V W : Plane K}

theorem inv_bot : invariant s ⊥ := by
  intro i x hx
  rw [show x = 0 from by simpa using hx,map_zero]
  exact Submodule.zero_mem _

theorem inv_top : invariant s ⊤ := fun _ _ _ => Submodule.mem_top

theorem inv_sup (v : invariant s V) (w : invariant s W) : invariant s (V ⊔ W) := by
  intro a x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,v a y hy,_,w a z hz,rfl⟩

theorem perpendicular_left (h : W ≤ V) (x : Space K) :
    perpendicular W (perpendicular V x) = perpendicular V x :=
  Submodule.starProjection_eq_self_iff.mpr
    (Submodule.orthogonal_le h (Vᗮ.starProjection_apply_mem x))

theorem perpendicular_right (h : W ≤ V) (x : Space K) :
    perpendicular V (perpendicular W x) = perpendicular V x := by
  have e := congrArg (perpendicular V) (split_plane W x)
  rwa [map_add,kills V (h (W.starProjection_apply_mem x)),add_zero] at e

theorem decreases {μ : Measure (Space K)} [IsProbabilityMeasure μ] {D E : ℝ}
    (d : 0 ≤ D) (orig : Ball.Hausdorff μ D)
    (proj : Ball.Hausdorff (μ.map (perpendicular V)) E) : E ≤ D := by
  obtain ⟨S,_,full,dimS⟩ := orig.full
  have pos := (lt_of_le_of_ne (zero_le _) (Ne.symm (Ball.full_nonzero μ full))).trans_le
    (Measure.le_map_apply_image (perpendicular V).continuous.measurable.aemeasurable S)
  apply (ENNReal.ofReal_le_ofReal_iff d).mp
  exact (proj.positive _ pos.ne').trans
    (((perpendicular V).lipschitz.dimH_image_le S).trans_eq dimS)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem prob : IsProbabilityMeasure (Natural.image r norm p) :=
  Measure.isProbabilityMeasure_map (Natural.measurable r norm).aemeasurable

theorem dim_eq {c' : A → Space K} {norm' : Layout.normalized s c'}
    (e : Natural.image r norm p = Natural.image r norm' p) :
    dim r norm p = dim r norm' p := by
  have d := (dim_spec r norm p).lower
  rw [e,(dim_spec r norm' p).lower] at d
  exact (ENNReal.ofReal_eq_ofReal_iff (nn r norm p) (nn r norm' p)).mp d.symm

theorem dim_bot : dim r (normalized norm ⊥) p = dim r norm p := by
  apply dim_eq
  rw [← projected_law r norm p inv_bot]
  have e : ⇑(perpendicular (⊥ : Plane K)) = id := by
    funext x
    exact Submodule.starProjection_eq_self_iff.mpr (by simp)
  rw [e,Measure.map_id]

theorem dim_top : dim r (normalized norm ⊤) p = 0 := by
  letI := prob r norm p
  have e : ⇑(perpendicular (⊤ : Plane K)) = fun _ => (0 : Space K) := by
    exact funext fun _ => kills _ Submodule.mem_top
  have h := projected_dim r norm p inv_top
  rw [e,Measure.map_const,measure_univ,one_smul] at h
  have t := h.positive {0} (by simp)
  rw [dimH_singleton,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at t
  exact le_antisymm t (nn r _ p)


theorem dim_congr {c' : A → Space K} {norm' : Layout.normalized s c'}
    (e : c = c') : dim r norm p = dim r norm' p := by
  subst c'
  rfl

theorem dim_nested (h : W ≤ V) :
    dim r (normalized (normalized norm V) W) p = dim r (normalized norm V) p := by
  apply dim_congr
  exact funext fun i => perpendicular_left h (c i)

theorem dim_sup (v : invariant s V) (w : invariant s W) :
    dim r (normalized norm (V ⊔ W)) p ≤ dim r (normalized (normalized norm V) W) p := by
  let norm' := normalized (normalized norm V) W
  letI := prob r norm' p
  have h := decreases (nn r norm' p) (dim_spec r norm' p) (projected_dim r norm' p (inv_sup v w))
  refine le_trans (le_of_eq ?_) h
  apply dim_congr
  funext i
  unfold offsets
  rw [perpendicular_right (le_sup_right : W ≤ V ⊔ W),perpendicular_right le_sup_left]

end CutOverlaps.Dictionary.MetricCode
