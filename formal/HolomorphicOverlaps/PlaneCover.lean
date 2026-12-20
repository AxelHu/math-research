import HolomorphicOverlaps.PlanePacking

/-!
# Exact reverse coverage from a near-identity open map

This argument replaces zero counting on a circular boundary. It applies
to the composition of the implemented map and the prescribed inverse,
so the target disks keep their given centers.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {Ω D L S U : Set ℂ} {φ : ι → ℂ → ℂ} {δ r τ : ℝ} {m : ℕ}
  {w : List (Packet ι)} {p q b : ℂ}

lemma Packet.valid.open_image (h : Packet.valid Ω φ L δ m w) (ctx : Stage Ω φ D L)
    (ho : IsOpen U) (hu : U ⊆ Packet.domain D w) : IsOpen (Packet.eval w '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  rw [← (h.analytic ctx x (hu hx)).hasStrictDerivAt.map_nhds_eq
    (h.noncritical ctx (hu hx)), Filter.mem_map]
  exact mem_of_superset (ho.mem_nhds hx) (subset_preimage_image (Packet.eval w) U)

lemma poleMap_open (b : ℂ) (ht : 0 < τ) (hq : q ∉ U) (hu : IsOpen U) :
    IsOpen (poleMap b q τ '' U) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨hn, hm⟩ := (poleMap_image ht hq).mp hz
  have ho : IsOpen ({b}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hs : z ∈ ({b}ᶜ : Set ℂ) := Ne.symm hn
  have hcont : ContinuousAt (poleMap q b τ) z :=
    (poleMap_continuous q τ (show b ∉ ({b}ᶜ : Set ℂ) by simp)).continuousAt (ho.mem_nhds hs)
  filter_upwards [ho.mem_nhds hs, hcont.eventually (hu.mem_nhds hm)] with y hy hv
  exact (poleMap_image ht hq).mpr ⟨Ne.symm hy, hv⟩

lemma near_identity_cover {g : ℂ → ℂ} (hr : 0 < r)
    (hu : IsOpen (g '' ball p r)) (hg : ContinuousOn g (closedBall p r))
    (he : ∀ z ∈ closedBall p r, dist (g z) z < r / 2) : p ∈ g '' ball p r := by
  let K := g '' closedBall p r
  let T := closedBall p (r / 2)
  have hk : IsCompact K := (isCompact_closedBall p r).image_of_continuousOn hg
  have hs : IsPreconnected T := (convex_closedBall p _).isPreconnected
  have hcov : T ⊆ (g '' ball p r) ∪ Kᶜ := by
    intro z hz
    by_cases h : z ∈ K
    · obtain ⟨x, hx, rfl⟩ := h
      have hsmall := he x hx
      rw [dist_comm] at hsmall
      have hv : dist x p < r := by
        linarith [dist_triangle x (g x) p, mem_closedBall.mp hz]
      exact Or.inl ⟨x, mem_ball.mpr hv, rfl⟩
    exact Or.inr h
  have hdis : Disjoint (g '' ball p r) Kᶜ :=
    disjoint_left.mpr fun _ hz hn => hn (image_mono ball_subset_closedBall hz)
  have hgp : g p ∈ T := mem_closedBall.mpr (he p (mem_closedBall_self hr.le)).le
  exact hs.subset_left_of_subset_union hu hk.isClosed.isOpen_compl hdis hcov
    ⟨_, hgp, mem_image_of_mem _ (mem_ball_self hr)⟩ (mem_closedBall_self (half_pos hr).le)

end HolomorphicOverlaps
