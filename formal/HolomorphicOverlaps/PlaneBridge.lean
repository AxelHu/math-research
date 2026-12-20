import HolomorphicOverlaps.PlaneNeighborhood

/-!
# The disk theorem for original words in a linearizing coordinate
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable (κ : Type*) [Finite κ] {ι : Type*} [Finite ι] {Ω Δ K : Set ℂ}
  {H : ℂ → ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {o μ : ℂ}
  {C : ℝ} {p q : ℕ → List ι} {u : ℕ → ℝ}

theorem Linearizer.compares (g : Linearizer Δ (word φ f) H o μ)
    (h : Neighborhood Ω Δ φ) (hword : f ≠ []) (hn : μ.im ≠ 0) (hs : ‖μ‖ < 1)
    (hz : ∃ i, φ i o ≠ o) (ha : ¬ AffineIn Ω φ)
    (hK : IsCompact K) (hne : K.Nonempty) (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (hf : FastOn φ p q K C u) : Compares κ Ω Δ φ H := by
  have hc := g.chart h.connected h.letters hn hs hz h.sub ha
  have hb := g.bounded (show μ ≠ 0 from fun hh => hn (by rw [hh]; rfl))
    h.compact h.contains ((h.returns hword).mono_right subset_closure)
  let a := g.toConformalMap
  obtain ⟨L, hL, ht, hr⟩ := h.guard a
  have hsub := hk.trans h.sub
  obtain ⟨B, hf'⟩ := a.fast (fun i => (h.letters i).maps) hK hsub hv hf
  have hi := hc.anchor (hK.image_of_continuousOn (a.image_continuous hsub))
    (hne.image H) (image_mono hsub) (fun i => a.maps_rechart hsub (hv i))
  refine ⟨L, hL, ht, hr, fun z r A b hball hA hin hfix => ?_⟩
  exact hc.fast_disks (fun i => a.inj_rechart (h.injective i) (h.letters i).maps)
    hb hi hf' (a.image_open h.sub h.domain) ht hL hr
    (fun i => a.maps_rechart h.sub (h.maps i)) hball hA hin hfix

end HolomorphicOverlaps
