import CutOverlaps.RealComparison

/-! Both real intervals may be chosen in any prescribed
neighborhood. Even the outer interval retains analyticity,
nonzero derivative and strict contraction of the generators. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift
open Components

variable {A : Type*} {f : A → ℝ → ℝ} {I : Set ℝ}

def Smooth (f : A → ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ a, AnalyticAt ℝ (f a) x ∧ 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1

theorem smooth_near [Finite A] {x : ℝ} (h : Smooth f x) :
    ∀ᶠ y in 𝓝 x, Smooth f y := by
  refine eventually_all.mpr fun a => ?_
  obtain ⟨d,nz,small⟩ := h a
  have k := d.deriv.continuousAt.abs
  exact d.eventually_analyticAt.and
    ((k.eventually (lt_mem_nhds nz)).and (k.eventually (gt_mem_nhds small)))

variable [MeasurableSpace A]

structure Enclosure (r : Realized f I Unit) : Prop where
  margin : I ⊆ interior r.core
  inner : Convex ℝ r.core
  outer : Convex ℝ r.outer
  smooth : ∀ x ∈ r.outer, Smooth f x

variable [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

theorem real_enclosure (compact : IsCompact I) (interval : Convex ℝ I)
    (inter : (interior I).Nonempty) (inv : ∀ a, MapsTo (f a) I I)
    (smooth : ∀ a, AnalyticOnNhd ℝ (f a) I)
    (bound : ∀ a, ∀ x ∈ I, 0 < |deriv (f a) x| ∧ |deriv (f a) x| < 1)
    {Ω : Set ℝ} (openΩ : IsOpen Ω) (sub : I ⊆ Ω) :
    ∃ r : Realized f I Unit, Enclosure r ∧ r.outer ⊆ Ω := by
  obtain ⟨T,_,_,inside,_,V,s⟩ := interval_margin compact interval inv smooth
    (fun a x hx => abs_pos.mp (bound a x hx).1) (fun a x hx => (bound a x hx).2)
  let W := (Ω ∩ interior T) ∩ interior {x | Smooth f x}
  have good : IsOpen W := (openΩ.inter isOpen_interior).inter isOpen_interior
  have cover : I ⊆ W := fun x hx => ⟨⟨sub hx,inside hx⟩,mem_interior_iff_mem_nhds.mpr
    (smooth_near (f := f) (x := x) fun a => ⟨smooth a x hx,bound a x hx⟩)⟩
  have incl : W ⊆ V := fun _ hz => s.sub (interior_subset hz.1.2)
  obtain ⟨r,hr,valid⟩ := compact.exists_cthickening_subset_open good cover
  let K := cthickening r I
  have cK : IsCompact K := compact.cthickening
  have convexK : Convex ℝ K := interval.cthickening r
  have margin : I ⊆ interior K :=
    (self_subset_thickening hr I).trans (thickening_subset_interior_cthickening _ _)
  have inward (a : A) : MapsTo (f a) K (interior K) := by
    intro x hx
    have hit : x ∈ ⋃ y ∈ I, closedBall y r := by
      rw [←compact.cthickening_eq_biUnion_closedBall hr.le]
      exact hx
    obtain ⟨y,hy,dist_xy⟩ := mem_iUnion₂.mp hit
    by_cases eq : x = y
    · subst x
      exact margin (inv a hy)
    have shrink := s.strict a x (incl (valid hx)) y (incl (cover hy)) eq
    exact thickening_subset_interior_cthickening _ _
      (ball_subset_thickening (inv a hy) r (mem_ball.mpr
        (shrink.trans_le (mem_closedBall.mp dist_xy))))
  let D := {z | ∀ a, f a z ∈ K}
  have extendible : K ⊆ W ∩ interior D := by
    intro x hx
    refine ⟨valid hx,mem_interior_iff_mem_nhds.mpr (eventually_all.mpr fun a => ?_)⟩
    exact (s.differentiable a (incl (valid hx))).continuousAt
      (mem_interior_iff_mem_nhds.mp (inward a hx))
  obtain ⟨d,hd,more⟩ := cK.exists_cthickening_subset_open (good.inter isOpen_interior) extendible
  let J := cthickening d K
  have inV : J ⊆ V := fun _ hz => incl (more hz).1
  have sys : RegularSystem f K J :=
    ⟨cK.cthickening,(self_subset_thickening hd K).trans (thickening_subset_interior_cthickening _ _),
      fun a _ hz => interior_subset (more hz).2 a,
      fun a x hx y hy => s.strict a x (inV hx) y (inV hy),
      fun a => (s.injective a).mono inV,fun a x hx => s.regular a x (inV hx)⟩
  have all : ∀ x ∈ J, Smooth f x := fun _ h => interior_subset (more h).1.2
  have smoothK : ∀ a, AnalyticOnNhd ℝ (f a) K := fun a x hx => (all x (sys.sub hx) a).1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp cK
  have subK := margin.trans interior_subset
  obtain ⟨x,hx⟩ := inter
  let x₀ : K := ⟨x,subK (interior_subset hx)⟩
  let Z := (Subtype.val : K → ℝ) ⁻¹' I
  have closed : IsClosed Z := compact.isClosed.preimage continuous_subtype_val
  have live : Z.Nonempty := ⟨x₀,show x ∈ I from interior_subset hx⟩
  have forward (a : A) : MapsTo (sys.inner a).map Z Z := fun _ h => inv a h
  let point := sys.shrinking.line x₀ isometry_subtype_coe
  exact ⟨⟨K,J,subK,sys,point,fun w => sys.shrinking.in_closed x₀ closed live forward w,
      sys.original convexK.isPreconnected subK ⟨x,hx⟩ smoothK⟩,
    ⟨margin,convexK,convexK.cthickening d,all⟩,fun _ hz => (more hz).1.1.1⟩

end CutOverlaps.Lift
