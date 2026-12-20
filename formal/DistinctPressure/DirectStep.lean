import DistinctPressure.DirectOrbit

noncomputable section

open Set

namespace DistinctPressure

variable {I : Set ℝ} {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {d : ℕ} {G : GermFields I V} {T : ι → V →ₗ[ℝ] V} {f : ι → ℝ → ℝ}

/-- Prepending a letter to a normalized chart gives exactly the image of
the previous span. Only a pointwise affine normalization is assumed. -/
theorem chartFrame_step (hinf : I.Infinite) (hu : UniqueDiffOn ℝ I)
    (ht : PullsBack G T f) (i : ι) (hm : MapsTo (f i) I I)
    (hr : ∀ x ∈ I, deriv (f i) x ≠ 0)
    {A B : MarkerChart I} {F H : Fin (d+1) → V}
    (hf : ChartFrame G A F) (hh : ChartFrame G B H)
    {a b : ℝ} (he : ∀ x ∈ I, B.C x = a * A.C (f i x) + b) :
    Submodule.span ℝ (range H) = (Submodule.span ℝ (range F)).map (T i) := by
  have hd (x : ℝ) (hx : x ∈ I) :
      deriv B.C x = a * (deriv A.C (f i x) * deriv (f i) x) := by
    have h₁ := (B.analytic x hx).differentiableAt.hasDerivAt
    have h₂ := ((A.analytic _ (hm hx)).differentiableAt.hasDerivAt.comp x
      (differentiableAt_of_deriv_ne_zero (hr x hx)).hasDerivAt).const_mul a
    have h₃ := (h₂.add_const b).hasDerivWithinAt.congr_of_mem he hx
    exact (h₁.hasDerivWithinAt.derivWithin (hu x hx)).symm.trans (h₃.derivWithin (hu x hx))
  rw [Submodule.map_span, ← Set.range_comp]
  apply frame_span_of_affine G (fun x => A.C (f i x))
    (fun x => deriv A.C (f i x) * deriv (f i) x) a b _ _ _ _ (hh.independent hinf)
  · intro j x
    have hx := hf j ⟨f i x, hm x.property⟩
    rw [G.agree] at hx
    rw [Function.comp_apply, G.agree, ht i (F j) _ x.property, hx]
    simp only [div_eq_mul_inv, mul_inv, mul_assoc]
  · intro j x
    rw [hh j x, he _ x.property, hd _ x.property]

end DistinctPressure
