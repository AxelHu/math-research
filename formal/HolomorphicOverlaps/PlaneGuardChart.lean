import HolomorphicOverlaps.PlaneProbability

/-!
# A guard domain and a two-sided chart estimate on the original displacement scale

The constants are chosen before the state space and before any partition
of the original histories. Upper estimates cover errors between arbitrary
samples. The lower estimate also transports a nontrivial displacement.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω Δ L : Set ℂ} {H : ℂ → ℂ} {φ : ι → ℂ → ℂ}
  {η σ B a : ℝ}

lemma Neighborhood.guardDomain (h : Neighborhood Ω Δ φ) (g : ConformalMap Δ H)
    (hn : Ω.Nonempty) (hc : IsCompact L) (hb : closure (H '' Ω) ⊆ interior L)
    (hs : L ⊆ H '' Δ) :
    GuardDomain (H '' Δ) (H '' Ω) L (fun i => rechart Δ H (φ i)) := by
  have hi := (hn.image H).mono (subset_closure.trans (hb.trans interior_subset))
  exact ⟨hc, hi, hb, hs, fun i => g.regular_rechart (h.letters i),
    fun i => g.inj_rechart (h.injective i) (h.letters i).maps,
    fun i => g.maps_rechart h.sub (h.maps i)⟩

structure Margin (Ω Δ : Set ℂ) (H : ℂ → ℂ) (η σ B a : ℝ) : Prop where
  radius : 0 < σ
  upper_pos : 0 < B
  lower_pos : 0 < a
  small : B * σ ≤ η
  inside : ∀ x ∈ Ω, ∀ y, ‖y - x‖ ≤ σ → y ∈ Δ
  upper : ∀ x ∈ Ω, ∀ y, ‖y - x‖ ≤ σ → ∀ z, ‖z - x‖ ≤ σ →
    ‖H y - H z‖ ≤ B * ‖y - z‖
  lower : ∀ x ∈ Ω, ∀ y, ‖y - x‖ ≤ σ → a * ‖y - x‖ ≤ ‖H y - H x‖

theorem Neighborhood.margin (h : Neighborhood Ω Δ φ) (g : ConformalMap Δ H)
    (hn : Ω.Nonempty) (hη : 0 < η) :
    ∃ σ B a, Margin Ω Δ H η σ B a := by
  obtain ⟨r, hr, hs⟩ := h.compact.exists_cthickening_subset_open h.outer h.contains
  have hc : IsCompact (cthickening r (closure Ω)) := h.compact.cthickening
  have hx (x : ℂ) (h : x ∈ Ω) : x ∈ cthickening r (closure Ω) :=
    self_subset_cthickening _ (subset_closure h)
  have he : (cthickening r (closure Ω)).Nonempty := hn.mono (fun _ => hx _)
  have ha := g.analytic.mono hs
  obtain ⟨B, hB, hu⟩ := compact_upper hc ha
  obtain ⟨a, hal, hl⟩ := compact_lower hc he ha (g.injective.mono hs)
    (fun x h => g.regular _ (hs h))
  let σ := min r (η / B)
  have hy (x : ℂ) (h : x ∈ Ω) (y : ℂ) (hy : ‖y - x‖ ≤ σ) :
      y ∈ cthickening r (closure Ω) :=
    mem_cthickening_of_dist_le y x r _ (subset_closure h)
      (by rw [dist_eq_norm]; exact hy.trans (min_le_left _ _))
  refine ⟨σ, B, a, by unfold σ; positivity, hB, hal, ?_, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hB).mp (min_le_right _ _)
  · exact fun x h y hy' => hs (hy x h y hy')
  · exact fun x h y hy' z hz => hu z (hy x h z hz) y (hy x h y hy')
  · exact fun x h y hy' => hl y (hy x h y hy') x (hx x h)

end HolomorphicOverlaps
