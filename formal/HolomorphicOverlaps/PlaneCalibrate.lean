import HolomorphicOverlaps.PlaneMotionTest

/-!
# Choosing all geometric and information constants before sampling

An arbitrary smallness budget for the chart is allowed, even when it
is chosen after the geometric comparison lists have been constructed.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι κ : Type*} {U : Type} {Ω Δ L : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {δ e a α t : ℝ} {m : ℕ} {c : Coding ι U m}

structure Calibration (Ω Δ L : Set ℂ) (φ : ι → ℂ → ℂ) (H : ℂ → ℂ)
    (c : Coding ι U m) (A : Layout κ) (b : κ → κ) (W : κ → List (Packet ι))
    (δ e a α : ℝ) where
  η : ℝ
  B : ℝ
  M : ℝ
  d : ℝ
  σ : ℝ
  upper : ℝ
  lower : ℝ
  domain : Neighborhood Ω Δ φ
  chart : ConformalMap Δ H
  guard : GuardDomain (H '' Δ) (H '' Ω) L (reindex Δ H φ)
  action : DiskAction (H '' Δ) (reindex Δ H φ) (H '' Ω) L δ m A b e a W
  bounds : Constants (H '' Ω) L (reindex Δ H φ) c W e α η B M d
  chart_bounds : Margin Ω Δ H η σ upper lower

theorem DiskAction.calibrate [Finite κ] [Finite U]
    (h : DiskAction (H '' Δ) (reindex Δ H φ) (H '' Ω) L δ m A b e a W)
    (g : Neighborhood Ω Δ φ) (q : ConformalMap Δ H) (ho : Ω.Nonempty)
    (hl : GuardDomain (H '' Δ) (H '' Ω) L (reindex Δ H φ))
    (c : Coding ι U m) {p : ℂ} {r : ℝ} (ha : A.Room p r e) (hn : ∀ s, b s ≠ s)
    (he : 0 < e) (hα : 0 < α) (ht : 0 < t) :
    ∃ v : Calibration Ω Δ L φ H c A b W δ e a α, v.η ≤ t := by
  obtain ⟨η, B, M, d, hv⟩ := h.constants hl c ha hn he hα
  have hp := hv.control.positive
  have hsmall : 0 < min η t := by positivity
  have h₁ := min_le_left η t
  have h₂ : Constants (H '' Ω) L (reindex Δ H φ) c W e α (min η t) B M d :=
    ⟨⟨hsmall, h₁.trans hv.control.half,
      fun x hx => (closedBall_subset_closedBall h₁).trans (hv.control.guard x hx),
      hv.control.secants, hv.control.constant, hv.control.bound⟩, hv.threshold, hv.nonempty⟩
  obtain ⟨σ, u, l, hm⟩ := g.margin q ho hsmall
  exact ⟨⟨min η t, B, M, d, σ, u, l, g, q, hl, h, h₂, hm⟩, min_le_right _ _⟩

end HolomorphicOverlaps.Packet
