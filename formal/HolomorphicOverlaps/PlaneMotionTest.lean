import HolomorphicOverlaps.PlaneRealized

/-!
# Transporting the lower bound on a compact test set

Analyticity and the test are demanded only for actual states at the
ends of marked steps. Each incident graph vertex inherits both.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Function

variable {ι I κ : Type*} {Ω Δ K : Set ℂ} {H F : ℂ → ℂ} {φ : ι → ℂ → ℂ}
  {η σ B a ε e τ δ : ℝ} {E : I → Prop} {l : I → I} {Q R : I → ℂ → ℂ}

def Moves (Ω K : Set ℂ) (F : ℂ → ℂ) (δ : ℝ) : Prop :=
  AnalyticOnNhd ℂ F Ω ∧ ∃ x ∈ K, δ < ‖F x - x‖

lemma Moves.recharted (hf : Moves Ω K F δ) (hk : K ⊆ Ω) (h : Margin Ω Δ H η σ B a)
    (g : ConformalMap Δ H) (ht : Ω ⊆ Δ) (hn : ∀ x ∈ Ω, ‖F x - x‖ ≤ σ) :
    Moves (H '' Ω) (H '' K) (rechart Δ H F) (a * δ) := by
  have hi : MapsTo (invFunOn H Δ) (H '' Ω) Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [g.injective.leftInvOn_invFunOn (ht hx)]
  have hm : MapsTo F Ω Δ := fun x hx => h.inside x hx _ (hn x hx)
  refine ⟨g.analytic.comp (hf.1.comp (g.inverse_analytic.mono (image_mono ht)) hi)
    (hm.comp hi), ?_⟩
  obtain ⟨x, hx, hu⟩ := hf.2
  refine ⟨H x, mem_image_of_mem H hx, ?_⟩
  rw [g.rechart_at _ (ht (hk hx))]
  exact (mul_lt_mul_of_pos_left hu h.lower_pos).trans_le (h.lower x (hk hx) _ (hn x (hk hx)))

lemma Selected.moves (hr : Selected E l (reindex Δ H Q) R)
    (hp : Cell E l Q Ω σ ε) (hq : ∀ i, E i → Moves Ω K (Q i) δ)
    (hk : K ⊆ Ω) (h : Margin Ω Δ H η σ B a)
    (g : ConformalMap Δ H) (ht : Ω ⊆ Δ) (y : I) (hy : ∃ i, E i ∧ l i = y) :
    Moves (H '' Ω) (H '' K) (R y) (a * δ) := by
  obtain ⟨i, hi, _, he⟩ := hr y hy
  rw [he]
  exact (hq i hi).recharted hk h g ht (hp.near i hi)

namespace Packet

def Test (I : Type*) [Fintype I] [DecidableEq I] (D K : Set ℂ) (A : Layout κ)
    (b : κ → κ) (W : κ → List (Packet ι)) (e η τ δ : ℝ) (u : Bool → κ) (r : ℕ) : Prop :=
  ∀ (F : κ → PartialEquiv I I) (R : I → ℂ → ℂ), Intertwines A b W F R e τ →
    CloseOn D R η → (∀ s y, y ∈ (F s).source → Moves D K (R y) δ) →
    ¬ short (F ∘ u) r

end Packet
end HolomorphicOverlaps
