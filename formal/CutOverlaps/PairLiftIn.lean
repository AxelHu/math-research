import CutOverlaps.EnclosedLift

/-! Keep both complex compacta inside a prescribed chart domain
and retain the given complex extension of the real letters. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Lift
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {K D : Set ℂ}

theorem tube_in [Finite A] (compact : IsCompact K) (convex : Convex ℝ K)
    (forward : ∀ a, MapsTo (g a) K K)
    (smooth : ∀ a, AnalyticOnNhd ℂ (g a) K)
    (slope : ∀ a, ∀ x ∈ K, deriv (g a) x ≠ 0 ∧ ‖deriv (g a) x‖ < 1)
    (pair : ∀ a, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      g a x ≠ g a y ∧ dist (g a x) (g a y) < dist x y)
    (op : IsOpen D) (sub : K ⊆ D) :
    ∃ I Ω, K ⊆ I ∧ IsCompact I ∧ Convex ℝ I ∧ IsOpen Ω ∧ I ⊆ Ω ∧ Ω ⊆ D ∧
      (∀ a, DifferentiableOn ℂ (g a) Ω) ∧ (∀ a, InjOn (g a) Ω) ∧
      (∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1) ∧
      (∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y) ∧
      (∀ a, MapsTo (g a) I (interior I)) := by
  obtain ⟨Ω,ho,inc,diff,inj,small,shrink⟩ := neighborhood compact smooth slope pair
  obtain ⟨r,hr,valid⟩ :=
    compact.exists_cthickening_subset_open (ho.inter op) (subset_inter inc sub)
  have inside : K ⊆ interior (cthickening r K) :=
    (self_subset_thickening hr K).trans (thickening_subset_interior_cthickening _ _)
  have cover := valid.trans inter_subset_left
  refine ⟨cthickening r K,Ω ∩ D,inside.trans interior_subset,compact.cthickening,
    convex.cthickening _,ho.inter op,valid,inter_subset_right,
    fun a => (diff a).mono inter_subset_left,fun a => (inj a).mono inter_subset_left,
    fun a x h => small a x (cover h),
    fun a x h y e => shrink a x (cover h) y (cover e),?_⟩
  intro a x hx
  have hit : x ∈ ⋃ y ∈ K, closedBall y r := by
    rw [←compact.cthickening_eq_biUnion_closedBall hr.le]
    exact hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hit
  by_cases e : x = y
  · subst x
    exact inside (forward a hy)
  have lt := (shrink a x (cover hx) y (inc hy) e).trans_le (mem_closedBall.mp hxy)
  exact thickening_subset_interior_cthickening _ _
    (ball_subset_thickening (forward a hy) r (mem_ball.mpr lt))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → ℝ → ℝ} {I : Set ℝ} {r : Realized f I Unit}

theorem Enclosure.compare_in (e : Enclosure r) (t : Trace f g r.core)
    (op : IsOpen D) (sub : line r.core ⊆ D)
    (inter : (interior I).Nonempty) (inv : ∀ a, MapsTo (f a) I I) :
    ∃ (J : Set ℂ) (q : Realized g J Unit), Comparison r q ∧ q.outer ⊆ D := by
  have c := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have live := (inter.mono interior_subset).mono r.contains
  have smooth (a) : AnalyticOnNhd ℝ (f a) r.core :=
    fun x hx => (e.smooth x (r.system.sub hx) a).1
  have bound (a) (x) (hx : x ∈ r.core) := (e.smooth x (r.system.sub hx) a).2
  have invK (a : A) : MapsTo (f a) r.core r.core :=
    fun _ hx => r.system.forward a (r.system.sub hx)
  have forward := t.forward invK
  obtain ⟨J,Ω,inside,cJ,vJ,ho,jsub,wide,diff,inj,small,shrink,strict⟩ :=
    tube_in (line_compact c) (line_convex e.inner) forward t.hol (t.derivative bound)
      (t.pairs e.inner smooth bound) op sub
  obtain ⟨q,core,exterior,_⟩ :=
    Realized.axis cJ ho jsub strict shrink small inj diff (line_compact c).isClosed
      (line_live live) inside forward (fun x hx => line_real x hx)
  have traceI : Trace f g I := ⟨fun a => (t.hol a).mono (image_mono r.contains),
    fun a _ h => t.eq a _ (r.contains h),fun a _ h => t.slope a _ (r.contains h)⟩
  have inK := inside.trans q.contains
  refine ⟨J,q,⟨⟨traceI,inv,inter,(image_mono r.contains).trans inK,?_,?_⟩,t,inK⟩,
    exterior.trans wide⟩
  · rw [core]
    exact vJ.isPreconnected
  rw [core]
  exact fun a => ((diff a).analyticOnNhd ho).mono jsub

end CutOverlaps.Lift
