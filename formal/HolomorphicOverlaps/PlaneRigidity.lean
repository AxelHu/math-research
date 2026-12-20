import HolomorphicOverlaps.PlanePower

/-!
# Uniform rigidity from approximate intertwining on a dense graph

The error exponent is independent of the number of vertices. Only
analyticity at graph endpoints is used in the compact propagation.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Guard Set Metric

variable {S I ι κ : Type*} {b : κ → κ} {u : Bool → κ}
  {F : κ → PartialEquiv I I} {p : ℂ} {A : Layout κ} {Ω D L K : Set ℂ}
  {e r δ η τ c t : ℝ} {m k : ℕ} {φ : ι → ℂ → ℂ} {W : κ → List (Packet ι)}
  {R : I → ℂ → ℂ}

namespace Power

theorem rigid (v : Power A D K e r c) (g : Arena S I κ b F)
    (ha : A.Room p r e) (h : Packet.DiskAction Ω φ D L δ m A b e c W)
    (hi : Packet.Intertwines A b W F R e τ)
    (hr : CloseOn D R η) (he : 0 < e) (hη : η ≤ e) (hη' : η ≤ 1)
    (hf : ∀ s y, y ∈ (F s).target → AnalyticOnNhd ℂ (R y) D)
    (hk : 0 < k) (hτ : 0 < τ) (hl : τ ≤ (1/2 : ℝ)^(v.loss*k)) :
    ∀ i, ∀ z ∈ K, ‖R (g.base i) z - z‖ ≤ (1/2 : ℝ)^k := by
  have hs (s : κ) : A.disk s 0 ⊆ D := (A.disk_mono _ he.le).trans (v.inside s)
  have hm := g.tracks h hi hs hr he hη hτ
  have hd (i : S) : DifferentiableOn ℂ (g.shift R i) D :=
    (hf _ _ (g.active i)).differentiableOn.sub differentiableOn_id
  have hb (i : S) : Buffered (g.shift R i) (A.center (g.label i)) (A.radius (g.label i)) e η :=
    ⟨(hd i).mono (v.inside _), fun z hz => hr _ z (v.inside _ hz)⟩
  obtain ⟨j, hj, h₀⟩ := v.consume k hk
  have hu := hm.uniform ha hη' hb v.scale (hl.trans hj)
  intro i
  have hi' : Propagation.UnitBound D (g.shift R i) :=
    ⟨hd i, fun z hz => (hr _ z hz).trans hη'⟩
  exact v.reach _ _ hi' k (fun x hx => (hu i x hx).trans h₀)

theorem obstruction [Fintype I] (v : Power A D K e r c) (ports : Ports b u)
    (ha : A.Room p r e) (h : Packet.DiskAction Ω φ D L δ m A b e c W)
    (hi : Packet.Intertwines A b W F R e τ)
    (hr : CloseOn D R η) (he : 0 < e) (hη : η ≤ e) (hη' : η ≤ 1)
    (hf : ∀ s y, y ∈ (F s).target → Moves D K (R y) t)
    (hk : 0 < k) (hτ : 0 < τ) (hl : τ ≤ (1/2 : ℝ)^(v.loss*k))
    (ht : (1/2 : ℝ)^k ≤ t) {w : I → ℝ} (hw : ∀ y, 0 ≤ w y)
    (h₁ : ∑ y, w y = 1) : ¬ ∀ s, AnalyticOverlaps.Guard.loss (F (u s)) w w ≤ 1/10 := by
  intro hsmall
  obtain ⟨T, ⟨i⟩, ⟨g⟩⟩ := ports.branch F hi.inverse hw h₁ hsmall
  have huv := v.rigid g ha h hi hr he hη hη' (fun s y hy => (hf s y hy).1) hk hτ hl
  obtain ⟨z, hz, hz'⟩ := (hf _ _ (g.active i)).2
  exact hz'.not_ge ((huv i z hz).trans ht)

end Power
end HolomorphicOverlaps
