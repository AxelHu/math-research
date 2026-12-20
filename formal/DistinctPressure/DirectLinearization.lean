import DistinctPressure.DirectCoordinate
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
Derive the hypotheses on the linearized interval from a single chosen
linearizing chart and a system without a common fixed point. There is no
separate assumption that the fixed point lies in the interior.
-/

noncomputable section

open Set

namespace DistinctPressure

variable {u v : ℝ} {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {f : ι → ℝ → ℝ} {h : MarkerChart (Icc u v)}

/-- A specified linearizing coordinate for one of the generators. -/
structure Linearization (u v : ℝ) (f : ι → ℝ → ℝ) (h : MarkerChart (Icc u v)) : Prop where
  lt : u < v
  maps : ∀ i, MapsTo (f i) (Icc u v) (Icc u v)
  regular : ∀ i x, x ∈ Icc u v → deriv (f i) x ≠ 0
  linear : ∃ i a, a ≠ 0 ∧ |a| < 1 ∧ ∀ x ∈ Icc u v, h.C (f i x) = a * h.C x
  noCommon : ∀ x ∈ Icc u v, ∃ i, f i x ≠ x

theorem Linearization.dilationModel (l : Linearization u v f h) :
    DilationModel (h.C '' Icc u v) (h.conjugate f) := by
  obtain ⟨i, a, ha, ha', he⟩ := l.linear
  have hf : ContinuousOn (f i) (Icc u v) := fun x hx =>
    (differentiableAt_of_deriv_ne_zero (l.regular i x hx)).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hp'⟩ := exists_mem_Icc_isFixedPt_of_mapsTo hf l.lt.le (l.maps i)
  have hz : h.C p = 0 := by
    have ht : h.C p = a * h.C p := by simpa only [hp'.eq] using he p hp
    by_contra hn
    have ha₁ : a = 1 := mul_right_cancel₀ hn (by rw [one_mul]; exact ht.symm)
    simp [ha₁] at ha'
  have hi : InjOn h.C (Icc u v) := by
    intro x hx y hy hxy
    exact (h.left hx).symm.trans ((congrArg h.L hxy).trans (h.left hy))
  have hinf := (Icc_infinite l.lt).image hi
  have hcont : ContinuousOn h.C (Icc u v) :=
    fun x hx => (h.analytic x hx).continuousAt.continuousWithinAt
  have hc := (isPreconnected_Icc.image h.C hcont).convex
  refine ⟨hinf, hc, uniqueDiffOn_convex hc
    (hc.nontrivial_iff_nonempty_interior.mp hinf.nontrivial), ⟨p, hp, hz⟩, ?_, ?_,
    ⟨i, a, ha, ha', ?_⟩, ?_⟩
  · rintro j _ ⟨x, hx, rfl⟩
    rw [h.conjugate_apply f j hx]
    exact mem_image_of_mem _ (l.maps j hx)
  · rintro j _ ⟨x, hx, rfl⟩
    rw [h.conjugate_deriv hx (l.maps j hx) (l.regular j x hx)]
    exact mul_ne_zero (h.regular (l.maps j hx)) (mul_ne_zero (l.regular j x hx) (h.inv_regular hx))
  · rintro _ ⟨x, hx, rfl⟩
    rw [h.conjugate_apply f i hx, he x hx]
  · obtain ⟨j, hj⟩ := l.noCommon p hp
    refine ⟨j, ?_⟩
    rw [← hz, h.conjugate_apply f j hp]
    exact mt (hi (l.maps j hp) hp) hj

/-- The operator hypotheses for stationary avoidance, in the original
coordinate system. -/
theorem Linearization.operator_conditions (l : Linearization u v f h)
    {G : GermFields (Icc u v) V} {T : ι → V →ₗ[ℝ] V} (ht : PullsBack G T f)
    (hn : ¬ ∀ i, ProjectiveOn (h.C '' Icc u v) (h.conjugate f i)) :
    (∀ i, Function.Injective (T i)) ∧ NoFiniteInvariant T := by
  have hc := ht.conjugate h l.maps l.regular
  exact ⟨l.dilationModel.injective hc, l.dilationModel.noFiniteInvariant hc hn⟩

end DistinctPressure
