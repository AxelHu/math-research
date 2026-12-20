import AnalyticOverlaps.FieldCoordinate

/-!
# Change of coordinate for individual maps and actual finite words
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

def rechart (Ω : Set ℂ) (H F : ℂ → ℂ) : ℂ → ℂ := H ∘ F ∘ invFunOn H Ω

variable {ι : Type*} {Ω D : Set ℂ} {H F : ℂ → ℂ} {z : ℂ} {φ : ι → ℂ → ℂ}

namespace Coordinate

lemma rechart_at (h : Coordinate Ω H) (F : ℂ → ℂ) (hz : z ∈ Ω) :
    rechart Ω H F (H z) = H (F z) := by
  simp only [rechart, comp_apply, h.injective.leftInvOn_invFunOn hz]

lemma maps_rechart (h : Coordinate Ω H) (hd : D ⊆ Ω) (hm : MapsTo F D D) :
    MapsTo (rechart Ω H F) (H '' D) (H '' D) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [h.rechart_at _ (hd hx)]
  exact mem_image_of_mem _ (hm hx)

lemma inj_rechart (h : Coordinate Ω H) (hi : InjOn F Ω) (hm : MapsTo F Ω Ω) :
    InjOn (rechart Ω H F) (H '' Ω) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  rw [h.rechart_at _ hx, h.rechart_at _ hy] at he
  exact congrArg H (hi hx hy (h.injective (hm hx) (hm hy) he))

lemma real_rechart (h : Coordinate Ω H) (hf : Branch Ω F) :
    RealOn (H '' Ω) (rechart Ω H F) := by
  rintro x ⟨y, hy, he⟩
  rw [← he, h.rechart_at _ hy]
  have hz : ((y.re : ℝ) : ℂ) = y := by
    exact Complex.ext rfl ((Complex.ofReal_im _).trans
      (h.reflects y hy (by rw [he, Complex.ofReal_im])).symm)
  have hm := (h.real.comp hf.real hf.maps) y.re (by rw [hz]; exact hy)
  simpa only [hz, comp_apply] using hm

lemma branch_rechart (h : Coordinate Ω H) (hf : Branch Ω F) :
    Branch (H '' Ω) (rechart Ω H F) := by
  have hi : MapsTo (invFunOn H Ω) (H '' Ω) Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [h.injective.leftInvOn_invFunOn hx]
  have ha : AnalyticOnNhd ℂ (rechart Ω H F) (H '' Ω) :=
    h.analytic.comp (hf.analytic.comp h.inverse_analytic hi) (hf.maps.comp hi)
  refine ⟨ha, h.maps_rechart (Subset.refl _) hf.maps, ?_, h.real_rechart hf⟩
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

lemma word_rechart (h : Coordinate Ω H) (hm : ∀ i, MapsTo (φ i) Ω Ω)
    (p : List ι) (hz : z ∈ Ω) :
    word (fun i => rechart Ω H (φ i)) p (H z) = H (word φ p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons i p ih =>
    simp only [word, comp_apply, h.rechart_at _ hz]
    exact ih (hm i hz)

end Coordinate
end AnalyticOverlaps.Field
