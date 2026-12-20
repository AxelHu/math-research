import HolomorphicOverlaps.PlaneGerm

/-!
# Original systems with a prescribed Koenigs coordinate

The ambient domains for the generators and coordinate may differ.
Only equality of germs at the nonreal fixed point is needed.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable (κ : Type*) [Finite κ] {ι : Type*} [Finite ι] {Ω V U K : Set ℂ}
  {φ : ι → ℂ → ℂ} {H : ℂ → ℂ} {f : List ι} {o : ℂ} {p q : ℕ → List ι}

theorem DomainSystem.prescribed (h : DomainSystem Ω V φ) (g : NonrealSystem Ω φ f o)
    (hu : IsOpen U) (hU : closure Ω ⊆ U) (ha : AnalyticOnNhd ℂ H U)
    (hi : InjOn H Ω)
    (he : H ∘ word φ f =ᶠ[𝓝 o] fun z => deriv (word φ f) o * H z)
    (hK : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop) :
    ∃ Δ, Neighborhood Ω Δ φ ∧ Δ ⊆ U ∧
      Linearizer Δ (word φ f) H o (deriv (word φ f) o) ∧ Compares κ Ω Δ φ H := by
  obtain ⟨Δ, hΔ, hsub⟩ := h.extend g.center hu hU
  have hz : ∃ i, φ i o ≠ o := not_forall.mp (fun hfix => g.separate ⟨o, g.center, hfix⟩)
  have hn : ∃ x ∈ Ω, H x ≠ H o := by
    obtain ⟨i, hi'⟩ := hz
    have hx := hΔ.maps i g.center
    exact ⟨φ i o, hx, fun h' => hi' (hi hx g.center h')⟩
  have hl := hΔ.germ g (ha.mono hsub) hn he
  exact ⟨Δ, hΔ, hsub, hl, hl.compares κ hΔ g.nonempty g.nonreal (hΔ.normalized g).1
    hz g.nonlinear hK hne hk hv (fast_positive_gap hK.isBounded hne hv heq hlog)⟩

end HolomorphicOverlaps
