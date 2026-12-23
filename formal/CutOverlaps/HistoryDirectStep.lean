import Mathlib.Analysis.RCLike.Basic
import CutOverlaps.HistoryDirectOrbit

/-! Scalar extension of #246, DirectStep. -/

noncomputable section

open Set

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {I : Set 𝕜} {V ι : Type*} [AddCommGroup V] [Module 𝕜 V]
  {d : ℕ} {G : GermFields I V} {T : ι → V →ₗ[𝕜] V} {f : ι → 𝕜 → 𝕜}

/-- Prepending a letter to a normalized chart gives exactly the image of
the previous span. Only a pointwise affine normalization is assumed. -/
theorem chartFrame_step (hinf : I.Infinite) (hu : UniqueDiffOn 𝕜 I)
    (ht : PullsBack G T f) (i : ι) (hm : MapsTo (f i) I I)
    (hr : ∀ x ∈ I, deriv (f i) x ≠ 0)
    {A B : MarkerChart I} {F H : Fin (d+1) → V}
    (hf : ChartFrame G A F) (hh : ChartFrame G B H)
    {a b : 𝕜} (he : ∀ x ∈ I, B.C x = a * A.C (f i x) + b) :
    Submodule.span 𝕜 (range H) = (Submodule.span 𝕜 (range F)).map (T i) := by
  have hd (x : 𝕜) (hx : x ∈ I) :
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

end CutOverlaps.History.Direct
