import HolomorphicOverlaps.PlaneGuardChart

/-!
# Representatives chosen inside the conditioning event

No approximation to an unused state is required. A selected output
representative is itself a recharted sample of the conditioned process.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set

variable {I : Type*} {Ω Δ : Set ℂ} {H : ℂ → ℂ}
  {E : I → Prop} {l : I → I} {P : I → ℂ → ℂ} {η σ B a ε : ℝ}

def reindex (Δ : Set ℂ) (H : ℂ → ℂ) (P : I → ℂ → ℂ) (i : I) := rechart Δ H (P i)

structure Cell (E : I → Prop) (l : I → I) (P : I → ℂ → ℂ)
    (Ω : Set ℂ) (σ ε : ℝ) : Prop where
  near : ∀ i, E i → ∀ x ∈ Ω, ‖P i x - x‖ ≤ σ
  diameter : ∀ i, E i → ∀ j, E j → l j = l i → ∀ x ∈ Ω, ‖P j x - P i x‖ ≤ ε

def Selected (E : I → Prop) (l : I → I) (P R : I → ℂ → ℂ) : Prop :=
  ∀ y, (∃ i, E i ∧ l i = y) → ∃ j, E j ∧ l j = y ∧ R y = P j

lemma Margin.near (h : Margin Ω Δ H η σ B a) (g : ConformalMap Δ H)
    (ht : Ω ⊆ Δ) (hp : Cell E l P Ω σ ε) (i : I) (hi : E i) :
    ∀ z ∈ H '' Ω, ‖reindex Δ H P i z - z‖ ≤ η := by
  rintro _ ⟨x, hx, rfl⟩
  rw [reindex, g.rechart_at _ (ht hx)]
  have hy := hp.near i hi x hx
  exact (h.upper x hx _ hy x (by simpa using h.radius.le)).trans
    ((mul_le_mul_of_nonneg_left hy h.upper_pos.le).trans h.small)

lemma Margin.cells (h : Margin Ω Δ H η σ B a) (g : ConformalMap Δ H)
    (ht : Ω ⊆ Δ) (hp : Cell E l P Ω σ ε) :
    ∃ R, Selected E l (reindex Δ H P) R ∧ CloseOn (H '' Ω) R η ∧
      ∀ i, E i → ∀ z ∈ H '' Ω,
        ‖R (l i) z - reindex Δ H P i z‖ ≤ B * ε := by
  classical
  let used (y : I) := ∃ i, E i ∧ l i = y
  let R (y : I) := if hy : used y then reindex Δ H P hy.choose else id
  have hs : Selected E l (reindex Δ H P) R := by
    intro y hy
    exact ⟨hy.choose, hy.choose_spec.1, hy.choose_spec.2, dif_pos hy⟩
  refine ⟨R, hs, ?_, ?_⟩
  · intro y z hz
    by_cases hy : used y
    · rw [show R y = reindex Δ H P hy.choose from dif_pos hy]
      exact h.near g ht hp _ hy.choose_spec.1 z hz
    · have hη := (mul_pos h.upper_pos h.radius).trans_le h.small
      rw [show R y = id from dif_neg hy]
      simpa using hη.le
  · rintro i hi _ ⟨x, hx, rfl⟩
    obtain ⟨j, hj, he, hr⟩ := hs _ ⟨i, hi, rfl⟩
    rw [hr, reindex, reindex, g.rechart_at _ (ht hx), g.rechart_at _ (ht hx)]
    exact (h.upper x hx _ (hp.near j hj x hx) _ (hp.near i hi x hx)).trans
      (mul_le_mul_of_nonneg_left (hp.diameter i hi j hj he x hx) h.upper_pos.le)

end HolomorphicOverlaps
