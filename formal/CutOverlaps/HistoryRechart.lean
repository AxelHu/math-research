import CutOverlaps.HistoryReturns

/-! A uniform lower bound for the reindexed letters on the smaller
chart. The inverses used by the two recharts agree on that chart,
so no extension of the smaller inverse is assumed. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical
namespace CutOverlaps.History

variable {ι : Type*} [Finite ι] {i : ι} {Ω Δ S K E : Set ℂ}
    {φ : ι → ℂ → ℂ} {H : ℂ → ℂ} {p q : ℕ → List ι} {e : ℕ → ℝ}
    {C a b d s : ℝ}

theorem rechart_bound (i : ι) (h : Coordinate S H)
    (tube : ∀ j, TubeBranch S (φ j))
    (hΔ : IsOpen Δ) (hc : IsCompact (closure Δ)) (sub : closure Δ ⊆ S)
    (live : Δ.Nonempty) :
    ∃ κ > 0, ∀ j, LowerOn (H '' Δ) (reindex Δ H φ j) κ := by
  have ch := h.restrict (subset_closure.trans sub) hΔ
  have small := image_mono (f := H) sub
  have compact := hc.image_of_continuousOn (h.image_continuous sub)
  have branch (j) := h.branch_rechart (tube j).toBranch
  obtain ⟨κ,hκ,lower⟩ := uniform_lower (φ := reindex S H φ) compact
    ((live.mono subset_closure).image H) (fun j => (branch j).analytic.mono small)
    (fun j => (h.inj_rechart (tube j).injective (tube j).maps).mono small)
    (fun j z hz => (branch j).noncritical z (small hz)) i
  refine ⟨κ,hκ,?_⟩
  rintro j _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have lo := lower j _ (mem_image_of_mem _ (subset_closure hx))
    _ (mem_image_of_mem _ (subset_closure hy))
  simp only [reindex,h.rechart_at _ (sub (subset_closure hx)),
    h.rechart_at _ (sub (subset_closure hy))] at lo
  rw [reindex,ch.rechart_at _ hx,ch.rechart_at _ hy]
  exact lo

end CutOverlaps.History
