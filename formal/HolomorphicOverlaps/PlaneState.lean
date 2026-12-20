import HolomorphicOverlaps.PlaneMonitor

/-!
# Analytic control of the sampled states and their label diameters
-/

noncomputable section
namespace HolomorphicOverlaps.History
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric

structure State (O : Set ℂ) (R : ℂ → ℂ) (δ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ R O
  near : ∀ x ∈ O, ‖R x - x‖ ≤ δ

variable {I ι : Type*} {Ω O K : Set ℂ} {φ : ι → ℂ → ℂ}
  {δ σ r : ℝ} {P Q : ℂ → ℂ} {E : I → Prop} {p : I → I} {C : Cut I} {k : ℕ}

lemma State.difference (h : State O P δ) (h' : State O Q δ) (hd : δ ≤ 1/2) :
    Propagation.UnitBound O (fun x => P x - Q x) := by
  refine ⟨h.analytic.differentiableOn.sub h'.analytic.differentiableOn, ?_⟩
  intro x hx
  have hq := h'.near x hx
  rw [norm_sub_rev] at hq
  linarith [norm_sub_le_norm_sub_add_norm_sub (P x) x (Q x), h.near x hx]

lemma State.images (h : State O P δ) (g : Monitor Ω O K φ) (hd : δ ≤ g.slack) :
    MapsTo P K Ω := by
  intro x hx
  apply g.buffer x hx
  rw [mem_closedBall, dist_eq_norm]
  exact (h.near x (g.domain.sub (g.subset hx))).trans hd

theorem Binning.cell [Fintype I] {X : I → ℂ → ℂ}
    (h : Binning E p X K r C) (g : Monitor Ω O K φ)
    (hx : ∀ i, E i → State O (X i) δ) (hd : δ ≤ 1/2) (hσ : δ ≤ σ)
    (hu : (views E X K).card * r ≤ (1/2 : ℝ)^(g.expose*k)) :
    Cell E C.label X Ω σ ((1/2)^k) := by
  refine ⟨fun i hi y hy => ((hx i hi).near y (g.domain.sub hy)).trans hσ, ?_⟩
  intro i hi j hj hl z hz
  exact g.read _ ((hx j hj).difference (hx i hi) hd) k
    (fun x hx => (h.span i hi j hj hl.symm x hx).trans hu) z (subset_closure hz)

end HolomorphicOverlaps.History
