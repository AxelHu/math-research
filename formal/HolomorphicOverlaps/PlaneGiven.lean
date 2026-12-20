import HolomorphicOverlaps.PlaneExtension

/-!
# Disk comparisons in a prescribed Koenigs coordinate

The input coordinate need only conjugate the chosen word on the original
domain. Analytic continuation supplies the identity on the guard.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι : Type*} {Ω Δ V U K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {f : List ι} {o μ : ℂ} {p q : ℕ → List ι}

theorem Neighborhood.propagate (h : Neighborhood Ω Δ φ) (g : ConformalMap U H)
    (hU : Δ ⊆ U) (ho : o ∈ Ω) (hz : H o = 0)
    (he : ∀ x ∈ Ω, H (word φ f x) = μ * H x) :
    Linearizer Δ (word φ f) H o μ := by
  have ha := g.analytic.mono hU
  refine ⟨⟨h.outer, ha, fun z hy => g.regular z (hU hy), g.injective.mono hU⟩,
    h.sub ho, hz, ?_⟩
  let F := word φ f
  have hr : Regular Δ F := Regular.words h.letters _
  have heq : EqOn (H ∘ F) (fun x => μ * H x) Δ := by
    apply (ha.comp hr.analytic hr.maps).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const.mul ha) h.connected (h.sub ho)
    filter_upwards [h.domain.mem_nhds ho] with x hx
    exact he x hx
  exact fun _ hx => heq hx

theorem DomainSystem.given (κ : Type*) [Finite κ] [Finite ι] (h : DomainSystem Ω V φ)
    (g : ConformalMap U H) (hU : closure Ω ⊆ U) (ho : o ∈ Ω) (h₀ : H o = 0)
    (he : ∀ x ∈ Ω, H (word φ f x) = μ * H x)
    (hword : f ≠ []) (hn : μ.im ≠ 0) (hs : ‖μ‖ < 1)
    (hz : ¬ ∃ x ∈ Ω, ∀ i, φ i x = x) (ha : ¬ AffineIn Ω φ)
    (hK : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop) :
    ∃ Δ, Neighborhood Ω Δ φ ∧ Δ ⊆ U ∧ Compares κ Ω Δ φ H := by
  obtain ⟨Δ, hΔ, hsub⟩ := h.extend ho g.domain hU
  have hg := hΔ.propagate g hsub ho h₀ he
  refine ⟨Δ, hΔ, hsub, hg.compares κ hΔ hword hn hs ?_ ha hK hne hk hv
    (fast_positive_gap hK.isBounded hne hv heq hlog)⟩
  exact not_forall.mp (fun hfix => hz ⟨o, ho, hfix⟩)

end HolomorphicOverlaps
