import HolomorphicOverlaps.PlaneFastChange

/-!
# The geometry of a complex linearizing coordinate
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω Δ K : Set ℂ} {H F : ℂ → ℂ} {φ : ι → ℂ → ℂ}
  {f : List ι} {o μ : ℂ}

def AffineIn (Ω : Set ℂ) (φ : ι → ℂ → ℂ) : Prop :=
  ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω ∧ InjOn h Ω ∧
    ∀ i, ∃ a b : ℂ, ∀ z ∈ Ω, h (φ i z) = a * h z + b

structure Linearizer (Δ : Set ℂ) (F H : ℂ → ℂ) (o μ : ℂ) : Prop
    extends ConformalMap Δ H where
  center : o ∈ Δ
  origin : H o = 0
  equation : ∀ z ∈ Δ, H (F z) = μ * H z

namespace Linearizer

lemma chart (h : Linearizer Δ (word φ f) H o μ) (hc : IsPreconnected Δ)
    (hm : ∀ i, Regular Δ (φ i)) (hn : μ.im ≠ 0) (hs : ‖μ‖ < 1)
    (hz : ∃ i, φ i o ≠ o) (hk : Ω ⊆ Δ) (ha : ¬ AffineIn Ω φ) :
    Chart (H '' Δ) (fun i => rechart Δ H (φ i)) f μ := by
  let g := h.toConformalMap
  refine ⟨g.image_open (Subset.refl _) g.domain, hc.image H g.analytic.continuousOn,
    ⟨o, h.center, h.origin⟩, fun i => g.regular_rechart (hm i), ?_, hn, hs, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [g.word_rechart (fun i => (hm i).maps) _ hx, h.equation _ hx]
  · obtain ⟨i, hi⟩ := hz
    refine ⟨i, ?_⟩
    rw [← h.origin, g.rechart_at _ h.center]
    exact fun he => hi (g.injective ((hm i).maps h.center) h.center he)
  · by_contra! hall
    refine ha ⟨H, g.analytic.mono hk, g.injective.mono hk, ?_⟩
    intro i
    obtain ⟨a, b, hab⟩ := hall i
    refine ⟨a, b, fun z h' => ?_⟩
    rw [← g.rechart_at _ (hk h')]
    exact hab _ (mem_image_of_mem H (hk h'))

lemma bounded (h : Linearizer Δ F H o μ) (hn : μ ≠ 0)
    (hk : IsCompact K) (hs : K ⊆ Δ) (hm : MapsTo F Δ K) :
    Bornology.IsBounded (H '' Δ) := by
  have hi := hk.image_of_continuousOn (h.analytic.continuousOn.mono hs)
  refine (hi.image (continuous_const.mul continuous_id :
    Continuous (fun z : ℂ => μ⁻¹ * z))).isBounded.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨H (F x), mem_image_of_mem _ (hm hx), by
    change μ⁻¹ * H (F x) = H x
    rw [h.equation _ hx, inv_mul_cancel_left₀ hn]⟩

end Linearizer
end HolomorphicOverlaps
