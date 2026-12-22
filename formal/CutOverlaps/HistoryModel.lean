import CutOverlaps.HistoryAttract

/-! Pole maps on the two complementary tests. The free-motion result
from PlaneFractional is localized using the upper arena. The two tests
and inverse covering argument follow PlaneTwoTests. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

namespace Arena
variable {ι κ ν : Type*} [Finite κ] [Finite ν] {Ω D L A B J : Set ℂ}
  {φ : ι → ℂ → ℂ} {q b p : ℂ} {R r η δ τ : ℝ}
  {E : κ → Set ℂ} {F : ν → Set ℂ}

theorem fractional (ctx : Arena Ω φ D L p R)
    (hc : IsCompact J) (hs : IsPreconnected Jᶜ) (hb : b ∉ J) (ht : 0 < τ)
    (h₀ : J ⊆ closedBall p R) (h₁ : MapsTo (poleMap q b τ) J (closedBall p R)) :
    Reach Ω φ D L J (poleMap q b τ) :=
  ctx.realize (FreeMotion.pole_map q hc hs hb ht) hc (poleMap_continuous q τ hb) h₀ h₁

theorem choose_model (ctx : Arena Ω φ D L p R)
    (hE : Packing E) (hF : Packing F)
    (hA : A = ⋃ i, E i) (hB : B = ⋃ i, F i)
    (h₀ : A ⊆ closedBall p R) (h₁ : B ⊆ closedBall p R)
    (hq : q ∉ B) (hb : b ∉ A) (hqi : q ∈ ball p R) (hbi : b ∈ ball p R)
    (he : 0 < η) : ∃ τ : ℝ, 0 < τ ∧
      MapsTo (poleMap q b τ) A (ball q η) ∧
      MapsTo (poleMap b q τ) B (ball b η) ∧
      Reach Ω φ D L (A ∪ poleMap b q τ '' B) (poleMap q b τ) := by
  have ha : IsCompact A := hA ▸ hE.compact
  have hf : IsCompact B := hB ▸ hF.compact
  have hu := pole_into ha hb (isOpen_ball.inter isOpen_ball) ⟨mem_ball_self he, hqi⟩
  have hv := pole_into hf hq ((isOpen_ball.inter isOpen_ball).inter ha.isClosed.isOpen_compl)
    ⟨⟨mem_ball_self he, hbi⟩, hb⟩
  obtain ⟨t, ht, hm, hn⟩ :=
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (hu.and hv)).exists
  have hdis : Disjoint A (poleMap b q t '' B) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨z, hz, rfl⟩
    exact (hn hz).2 hx
  have hs : IsPreconnected (A ∪ poleMap b q t '' B)ᶜ := by
    rw [hA, hB] at hdis ⊢
    exact hE.two_tests hF ht (hB ▸ hq) hdis
  refine ⟨t, ht, fun _ hz => (hm hz).1, fun _ hz => (hn hz).1.1, ?_⟩
  apply ctx.fractional (ha.union (hf.image_of_continuousOn (poleMap_continuous _ _ hq)))
    hs _ ht
  · exact union_subset h₀ (image_subset_iff.mpr fun _ hz => ball_subset_closedBall (hn hz).1.2)
  · intro z hz
    rcases hz with h | h
    · exact ball_subset_closedBall (hm h).2
    exact h₁ ((poleMap_image ht hq).mp h).2
  intro hz
  exact hz.elim hb (fun h => ((poleMap_image ht hq).mp h).1 rfl)

lemma read_model (ctx : Arena Ω φ D L p R) (i : ι) (ht : 0 < τ)
    (hh : Reach Ω φ D L (A ∪ poleMap b q τ '' B) (poleMap q b τ))
    (hu : MapsTo (poleMap q b τ) A (ball q (η / 2)))
    (hv : MapsTo (poleMap b q τ) B (ball b (η / 2))) (hq : q ∉ B)
    (hr : 0 < r) (hk : ∀ x ∈ J, closedBall x r ⊆ B) (he : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∃ w : List (Packet ι), Packet.valid Ω φ L δ m w ∧
      Packet.Sends D w A (ball q η) ∧ Packet.Sends D (Packet.turn w) J (ball b η) := by
  let ε := min δ (min (η / 2) (r / 2))
  obtain ⟨v, hs, hm, hn⟩ := hh ε (by unfold ε; positivity)
  filter_upwards [ctx.toSurface.package (hs.mono (min_le_left _ _)) i] with m h
  obtain ⟨w, hw, hsteps⟩ := h
  have hdom : A ∪ poleMap b q τ '' B ⊆ Packet.domain D w := by
    rw [Packet.domain, hsteps]
    exact fun _ hz => hm _ hz
  have herr (z : ℂ) (hz : z ∈ A ∪ poleMap b q τ '' B) :
      dist (Packet.eval w z) (poleMap q b τ z) < min (η / 2) (r / 2) := by
    rw [Packet.eval, hsteps]
    exact (hn z hz).trans_le (min_le_right _ _)
  refine ⟨w, hw, ⟨subset_union_left.trans hdom, ?_⟩, ?_⟩
  · intro z hz
    rw [mem_ball]
    exact (dist_triangle _ (poleMap q b τ z) _).trans_lt
      ((add_lt_add (lt_min_iff.mp (herr z (Or.inl hz))).1
        (mem_ball.mp (hu hz))).trans_eq (add_halves _))
  exact ctx.toSurface.return_on hw hq ht hr hk (subset_union_right.trans hdom)
    (fun z hz => (lt_min_iff.mp (herr z (Or.inr hz))).2)
    (hv.mono (Subset.refl _) (ball_subset_ball (half_le_self he.le)))

end Arena
end CutOverlaps.History
