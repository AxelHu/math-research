import CutOverlaps.IntervalGeometry

/-! The maps may send endpoints to endpoints. To obtain room
for every inverse branch, first enlarge the interval to a core
on which all maps land strictly inside. -/

noncomputable section
open Set Filter Metric Topology
namespace CutOverlaps.Components

variable {A : Type*} [Finite A] {g : A → ℝ → ℝ} {I : Set ℝ}

theorem interval_margin (compact : IsCompact I) (interval : Convex ℝ I)
    (forward : ∀ a, MapsTo (g a) I I)
    (smooth : ∀ a, AnalyticOnNhd ℝ (g a) I)
    (nz : ∀ a, ∀ x ∈ I, deriv (g a) x ≠ 0)
    (small : ∀ a, ∀ x ∈ I, |deriv (g a) x| < 1) :
    ∃ K, IsCompact K ∧ Convex ℝ K ∧ I ⊆ interior K ∧
      (∀ a, AnalyticOnNhd ℝ (g a) K) ∧ ∃ J, RegularSystem g K J := by
  let E := {x | ∀ a, AnalyticAt ℝ (g a) x ∧ deriv (g a) x ≠ 0 ∧ |deriv (g a) x| < 1}
  have near : I ⊆ interior E := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    refine eventually_all.mpr fun a => ?_
    have d := smooth a x hx
    exact d.eventually_analyticAt.and
      ((d.deriv.continuousAt.eventually_ne (nz a x hx)).and
        (d.deriv.continuousAt.abs.eventually (gt_mem_nhds (small a x hx))))
  obtain ⟨r,hr,valid⟩ := compact.exists_cthickening_subset_open isOpen_interior near
  let K := cthickening r I
  have all : K ⊆ E := valid.trans interior_subset
  have k := interval.cthickening r
  have c : IsCompact K := compact.cthickening
  have inside : I ⊆ interior K :=
    (self_subset_thickening hr I).trans (thickening_subset_interior_cthickening _ _)
  have smoothK (a : A) : AnalyticOnNhd ℝ (g a) K := fun _ h => (all h a).1
  have nzK (a : A) (x : ℝ) (hx : x ∈ K) := (all hx a).2.1
  have smallK (a : A) (x : ℝ) (hx : x ∈ K) := (all hx a).2.2
  refine ⟨K,c,k,inside,smoothK,interval_enlargement c k ?_ smoothK nzK smallK⟩
  intro a x hx
  have cover : x ∈ ⋃ y ∈ I, closedBall y r := by
    rw [←compact.cthickening_eq_biUnion_closedBall hr.le]
    exact hx
  obtain ⟨y,hy,dist_xy⟩ := mem_iUnion₂.mp cover
  have hyK := interior_subset (inside hy)
  by_cases eq : x = y
  · subst x
    exact inside (forward a hy)
  have shrink : dist (g a x) (g a y) < dist x y := by
    rcases lt_or_gt_of_ne eq with left|right
    · exact (real_pair k (smoothK a) (nzK a) (smallK a) hx hyK left).2
    rw [dist_comm,dist_comm x]
    exact (real_pair k (smoothK a) (nzK a) (smallK a) hyK hx right).2
  exact thickening_subset_interior_cthickening _ _
    (ball_subset_thickening (forward a hy) r (mem_ball.mpr
      (shrink.trans_le (mem_closedBall.mp dist_xy))))

end CutOverlaps.Components
