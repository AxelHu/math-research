import HolomorphicOverlaps.PlaneCell

/-!
# Exact identities of original histories in the comparison chart
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric

variable {ι I U κ : Type*} {Ω Δ L : Set ℂ} {H : ℂ → ℂ} {φ : ι → ℂ → ℂ}
  {η σ B a ε M e D : ℝ} {m : ℕ} {c : Coding ι U m} {W : κ → List (Packet ι)}
  [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ}
  {E : I → Prop} {C N : Cut I} {T : Transition w₀ E C N U}
  {P Q : I → ℂ → ℂ}

structure Realized (T : Transition w₀ E C N U) (Ω : Set ℂ)
    (A : U → ℂ → ℂ) (P Q : I → ℂ → ℂ) (σ ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  input : Cell E C.label P Ω σ ε
  output : Cell E N.label Q Ω σ ε
  step : ∀ i, E i → ∀ z ∈ Ω, P i (A (T.symbol i) z) = A (T.symbol i) (Q i z)

theorem Realized.chart (h : Realized T Ω (c.map φ) P Q σ ε)
    (g : Neighborhood Ω Δ φ) (q : ConformalMap Δ H)
    (hm : Margin Ω Δ H η σ B a)
    (hc : Packet.Control (H '' Ω) L (reindex Δ H φ) c W e η D M) :
    ∃ S R, Selected E N.label (reindex Δ H Q) R ∧ CloseOn (H '' Ω) R η ∧
      Representatives T (H '' Ω) L (c.map (reindex Δ H φ))
        S R (reindex Δ H P) (reindex Δ H Q) (B * ε) := by
  obtain ⟨S, _, _, hs⟩ := hm.cells q g.sub h.input
  obtain ⟨R, hr, hn, ht⟩ := hm.cells q g.sub h.output
  refine ⟨S, R, hr, hn, mul_nonneg hm.upper_pos.le h.nonneg, ?_, ?_, hs, ht⟩
  · intro i hi z hz
    apply hc.guard z hz
    rw [mem_closedBall, dist_eq_norm]
    exact hm.near q g.sub h.output i hi z hz
  · rintro i hi _ ⟨x, hx, rfl⟩
    have hy := hm.inside x hx _ (h.output.near i hi x hx)
    have hw := word_maps g.maps (c.decode (T.symbol i)) hx
    have hg (i : ι) := (g.letters i).maps
    have he := h.step i hi x hx
    unfold Coding.map at he
    unfold Coding.map reindex
    rw [q.word_rechart hg _ (g.sub hx), q.rechart_at _ (g.sub hw),
        q.rechart_at _ (g.sub hx), q.word_rechart hg _ hy, he]

end HolomorphicOverlaps
