import HolomorphicOverlaps.PlaneCoordinate

/-!
# Change of coordinate for individual maps and actual finite words
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {Ω D : Set ℂ} {H F : ℂ → ℂ} {z : ℂ} {φ : ι → ℂ → ℂ}

namespace ConformalMap

lemma rechart_at (h : ConformalMap Ω H) (F : ℂ → ℂ) (hz : z ∈ Ω) :
    rechart Ω H F (H z) = H (F z) := by
  simp only [rechart, comp_apply, h.injective.leftInvOn_invFunOn hz]

lemma maps_rechart (h : ConformalMap Ω H) (hd : D ⊆ Ω) (hm : MapsTo F D D) :
    MapsTo (rechart Ω H F) (H '' D) (H '' D) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [h.rechart_at _ (hd hx)]
  exact mem_image_of_mem _ (hm hx)

lemma inj_rechart (h : ConformalMap Ω H) (hi : InjOn F Ω) (hm : MapsTo F Ω Ω) :
    InjOn (rechart Ω H F) (H '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  rw [h.rechart_at _ hx, h.rechart_at _ hy] at he
  exact congrArg H (hi hx hy (h.injective (hm hx) (hm hy) he))

lemma regular_rechart (h : ConformalMap Ω H) (hf : Regular Ω F) :
    Regular (H '' Ω) (rechart Ω H F) := by
  have hi : MapsTo (invFunOn H Ω) (H '' Ω) Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [h.injective.leftInvOn_invFunOn hx]
  have ha : AnalyticOnNhd ℂ (rechart Ω H F) (H '' Ω) :=
    h.analytic.comp (hf.analytic.comp h.inverse_analytic hi) (hf.maps.comp hi)
  refine ⟨ha, h.maps_rechart (Subset.refl _) hf.maps, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ he
  have heq : rechart Ω H F ∘ H =ᶠ[𝓝 x] H ∘ F := by
    filter_upwards [h.domain.mem_nhds hx] with z hz
    exact h.rechart_at _ hz
  have h₁ := (ha (H x) (mem_image_of_mem _ hx)).differentiableAt.hasDerivAt.comp x
    (h.analytic x hx).differentiableAt.hasDerivAt
  have h₂ := (h.analytic (F x) (hf.maps hx)).differentiableAt.hasDerivAt.comp x
    (hf.analytic x hx).differentiableAt.hasDerivAt
  have hv := h₁.deriv.symm.trans (heq.deriv_eq.trans h₂.deriv)
  rw [he, zero_mul] at hv
  exact mul_ne_zero (h.regular _ (hf.maps hx)) (hf.noncritical x hx) hv.symm

lemma word_rechart (h : ConformalMap Ω H) (hm : ∀ i, MapsTo (φ i) Ω Ω)
    (p : List ι) (hz : z ∈ Ω) :
    word (fun i => rechart Ω H (φ i)) p (H z) = H (word φ p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons i p ih =>
    simp only [word, comp_apply, h.rechart_at _ hz]
    exact ih (hm i hz)

end ConformalMap
end HolomorphicOverlaps
