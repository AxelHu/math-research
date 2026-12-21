import CutOverlaps.GermPatching

/-! Uniform neighborhood on which strict contraction and
injectivity both survive. First work near pairs of points of
the original compact set, including the diagonal. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Lift
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {K : Set ℂ}

theorem pair_near {x y : ℂ} {f : ℂ → ℂ}
    (dx : AnalyticAt ℂ f x) (dy : AnalyticAt ℂ f y)
    (nz : deriv f x ≠ 0) (small : ‖deriv f x‖ < 1)
    (pair : x ≠ y → f x ≠ f y ∧ dist (f x) (f y) < dist x y) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), z.1 ≠ z.2 →
      f z.1 ≠ f z.2 ∧ dist (f z.1) (f z.2) < dist z.1 z.2 := by
  have bound : ∃ C : ℝ, ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y),
      dist z.1 z.2 ≤ C * dist (f z.1) (f z.2) := by
    by_cases e : x = y
    · subst y
      exact Nonsingular.diagonal dx.hasStrictDerivAt nz
    exact Nonsingular.distinct dx.continuousAt dy.continuousAt (pair e).1
  obtain ⟨C,lower⟩ := bound
  have upper := strict_pairs dx.hasStrictDerivAt small dy.continuousAt (fun e => (pair e).2)
  filter_upwards [lower,upper] with z l u
  intro e
  refine ⟨?_,u e⟩
  intro same
  rw [same,dist_self,mul_zero] at l
  exact (dist_pos.mpr e).not_ge l

theorem neighborhood [Finite A] (compact : IsCompact K)
    (smooth : ∀ a, AnalyticOnNhd ℂ (g a) K)
    (slope : ∀ a, ∀ x ∈ K, deriv (g a) x ≠ 0 ∧ ‖deriv (g a) x‖ < 1)
    (pair : ∀ a, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      g a x ≠ g a y ∧ dist (g a x) (g a y) < dist x y) :
    ∃ Ω, IsOpen Ω ∧ K ⊆ Ω ∧
      (∀ a, DifferentiableOn ℂ (g a) Ω) ∧ (∀ a, InjOn (g a) Ω) ∧
      (∀ a, ∀ x ∈ Ω, ‖deriv (g a) x‖ < 1) ∧
      (∀ a, ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → dist (g a x) (g a y) < dist x y) := by
  let E := {z : ℂ × ℂ | ∀ a, AnalyticAt ℂ (g a) z.1 ∧ ‖deriv (g a) z.1‖ < 1 ∧
    (z.1 ≠ z.2 → g a z.1 ≠ g a z.2 ∧ dist (g a z.1) (g a z.2) < dist z.1 z.2)}
  have near : K ×ˢ K ⊆ interior E := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    refine eventually_all.mpr fun a => ?_
    have d := smooth a x hx
    obtain ⟨nz,sm⟩ := slope a x hx
    have t := continuous_fst.tendsto (x,y)
    exact (t.eventually d.eventually_analyticAt).and
      ((t.eventually (d.deriv.continuousAt.norm.eventually (gt_mem_nhds sm))).and
        (pair_near d (smooth a y hy) nz sm (pair a x hx y hy)))
  obtain ⟨V,W,hV,hW,iV,iW,valid⟩ :=
    generalized_tube_lemma compact compact isOpen_interior near
  have all (x : ℂ) (hx : x ∈ V ∩ W) (y : ℂ) (hy : y ∈ V ∩ W) : (x,y) ∈ E :=
    interior_subset (valid ⟨hx.1,hy.2⟩)
  refine ⟨V ∩ W,hV.inter hW,subset_inter iV iW,?_,?_,?_,?_⟩
  · exact fun a x hx => ((all x hx x hx) a).1.differentiableAt.differentiableWithinAt
  · intro a x hx y hy eq
    exact Classical.byContradiction fun ne => (((all x hx y hy) a).2.2 ne).1 eq
  · exact fun a x hx => ((all x hx x hx) a).2.1
  exact fun a x hx y hy ne => (((all x hx y hy) a).2.2 ne).2

theorem tube [Finite A] (compact : IsCompact K) (convex : Convex ℝ K)
    (forward : ∀ a, MapsTo (g a) K K)
    (smooth : ∀ a, AnalyticOnNhd ℂ (g a) K)
    (slope : ∀ a, ∀ x ∈ K, deriv (g a) x ≠ 0 ∧ ‖deriv (g a) x‖ < 1)
    (pair : ∀ a, ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      g a x ≠ g a y ∧ dist (g a x) (g a y) < dist x y) :
    ∃ I Ω, K ⊆ I ∧ IsCompact I ∧ Convex ℝ I ∧ IsOpen Ω ∧ I ⊆ Ω ∧
      (∀ a, DifferentiableOn ℂ (g a) Ω) ∧ (∀ a, InjOn (g a) Ω) ∧
      (∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1) ∧
      (∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y) ∧
      (∀ a, MapsTo (g a) I (interior I)) := by
  obtain ⟨Ω,ho,sub,diff,inj,small,shrink⟩ := neighborhood compact smooth slope pair
  obtain ⟨r,hr,valid⟩ := compact.exists_cthickening_subset_open ho sub
  have inside : K ⊆ interior (cthickening r K) :=
    (self_subset_thickening hr K).trans (thickening_subset_interior_cthickening _ _)
  refine ⟨cthickening r K,Ω,inside.trans interior_subset,compact.cthickening,
    convex.cthickening _,ho,valid,diff,inj,fun a x h => small a x (valid h),
    fun a x h y e => shrink a x (valid h) y (valid e),?_⟩
  intro a x hx
  have cover : x ∈ ⋃ y ∈ K, closedBall y r := by
    rw [←compact.cthickening_eq_biUnion_closedBall hr.le]
    exact hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp cover
  by_cases e : x = y
  · subst x
    exact inside (forward a hy)
  have lt := (shrink a x (valid hx) y (sub hy) e).trans_le (mem_closedBall.mp hxy)
  exact thickening_subset_interior_cthickening _ _
    (ball_subset_thickening (forward a hy) r (mem_ball.mpr lt))

end CutOverlaps.Lift
