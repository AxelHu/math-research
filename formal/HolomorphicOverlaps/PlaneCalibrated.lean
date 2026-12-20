import HolomorphicOverlaps.PlaneCalibrate

/-!
# Simultaneous comparison and probability parameters for original systems

The common word size may be any sufficiently large integer. Its coding,
the positive lower bound on letter masses and the allowed displacement
of the chart may all be specified afterwards.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology Function

variable {ι κ : Type*} {Ω Δ L V K : Set ℂ} {φ : ι → ℂ → ℂ} {H : ℂ → ℂ}
  {f : List ι} {o : ℂ}

def Calibrated (κ : Type*) (Ω Δ L : Set ℂ) (φ : ι → ℂ → ℂ) (H : ℂ → ℂ) : Prop :=
  ∀ (z : ℂ) (r : ℝ) (A : Layout κ) (b : κ → κ), closedBall z r ⊆ H '' Ω →
    A.Room z r 0 → Involutive b → (∀ s, b s ≠ s) →
    ∃ e > 0, A.Room z r e ∧ ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∃ (W : κ → List (Packet ι)) (a : ℝ),
        Packet.DiskAction (H '' Δ) (reindex Δ H φ) (H '' Ω) L δ m A b e a W ∧
        (∀ s, Guarded L δ m (W s)) ∧
        ∀ (U : Type) [Finite U] (c : Coding ι U m) (α t : ℝ), 0 < α → 0 < t →
          ∃ v : Packet.Calibration Ω Δ L φ H c A b W δ e a α, v.η ≤ t

theorem OriginalDisks.calibrated [Finite κ] (h : OriginalDisks κ Ω φ f o)
    (ho : o ∈ Ω) :
    ∃ Δ H L, Neighborhood Ω Δ φ ∧ Linearizer Δ (word φ f) H o (deriv (word φ f) o) ∧
      deriv H o = 1 ∧ Calibrated κ Ω Δ L φ H := by
  obtain ⟨Δ, H, hΔ, hl, hd, L, hc, hb, hs, hu⟩ := h
  have hg := hΔ.guardDomain hl.toConformalMap ⟨o, ho⟩ hc hb hs
  refine ⟨Δ, H, L, hΔ, hl, hd, ?_⟩
  intro z r A b hz ha hi hn
  obtain ⟨e, he, hr, hm⟩ := hu z r A b hz ha hi hn
  refine ⟨e, he, hr, ?_⟩
  intro δ hδ
  filter_upwards [hm δ hδ] with m hgood
  obtain ⟨W, a, hw, hW⟩ := hgood
  refine ⟨W, a, hw, hW, ?_⟩
  intro U inst c α t hα ht
  exact Packet.DiskAction.calibrate hw hΔ hl.toConformalMap ⟨o, ho⟩ hg c hr hn he hα ht

end HolomorphicOverlaps
