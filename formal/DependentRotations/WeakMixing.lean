import DependentRotations.WeakSplit
import DependentRotations.WeakScale

/-!
# Mixing estimates for dependent blocks

The sequence W j consists of the words of j blocks. A draw of this type
uses its full marginal. The result conditions only on the existence of
the stated nets and the square-discrepancy and normalization hypotheses.
The remainder law is an independent original marginal, with no centering
hypothesis on its operators.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  {R : G → E ≃ₗᵢ[ℝ] E} {d : G → G → ℝ}
  {W : ℕ → Type*} [∀ j, Fintype (W j)] {p : ∀ j, W j → ℝ}
  {T : ∀ j, W j → E ≃ₗᵢ[ℝ] E} {N M : ℕ} {c δ L D β : ℝ}

/-- Finite version, with every cut and every spelling in the average. -/
theorem mixed_bound {V : Type*} [Fintype V] {q : V → ℝ}
    (hN : 0 < N) (hp : ∀ j ≤ N, Weights (p j)) (hq : Weights q)
    (hc : 0 < c) (hmin : ∀ u, c ≤ p 1 u)
    (hT : ∀ j ≤ N, ∀ u, Normalizes μ R d (T j u).symm)
    (hn : RatioNet (T 1) (orbitAction R) d M δ)
    (hdrop : ∀ y, meanCost (T 1) (p 1) N (prefixMean p T) y ≤ D * ‖y‖^2)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hb : cutFactor M c D ≤ β) (hb' : β ≤ 1/2)
    {x : E} (hx : CenteredOrbit μ (orbitAction R) d x L) (k : ℕ) (B : V → E ≃ₗᵢ[ℝ] E) :
    ‖adjMean (mixedWeight p q N k) (mixedOp T B N k) x‖ ≤
      β^k * ‖x‖ + 2 * δ * L := by
  rw [adjMean_mixed]
  exact hn.final_bound hc hmin hN (fun j hj => (hp j hj.le).contract (T j))
    (fun j hj => (hp j hj).preserves (hT j hj) hL) hdrop hδ hL hb hb' hx k
    (adjMean q B) (hq.contract B)

/-- Polynomial accuracy for a prescribed number of independent repetitions.
Here b is the original block length and V t indexes the possible final
words of length t. The estimates hold simultaneously for all centered x
and for every Lipschitz bound on the orbit. -/
theorem mixed_eventually {V : ℕ → Type*} [∀ t, Fintype (V t)]
    {q : ∀ t, V t → ℝ} {b k : ℕ} {γ C : ℝ}
    (hb : 0 < b) (hk : 0 < k)
    (hp : ∀ j, Weights (p j)) (hq : ∀ t, Weights (q t))
    (hc : 0 < c) (hmin : ∀ u, c ≤ p 1 u)
    (hT : ∀ j, ∀ u, Normalizes μ R d (T j u).symm)
    (hγ : 0 < γ) (hC : 0 ≤ C)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y,
      meanCost (T 1) (p 1) N (prefixMean p T) y ≤ C * (N:ℝ)^(-γ) * ‖y‖^2)
    (a K B : ℝ) (hn : ∀ᶠ m : ℕ in atTop, ∃ M : ℕ, (M:ℝ) ≤ K * Real.log m ^ a ∧
      RatioNet (T 1) (orbitAction R) d M ((m:ℝ)^(-B)))
    (U : ∀ t, V t → E ≃ₗᵢ[ℝ] E) :
    ∀ᶠ m : ℕ in atTop,
      let N := m / (b * k)
      let t := m % (b * k)
      Weights (mixedWeight p (q t) N k) ∧
      ∀ L : ℝ, 0 ≤ L → ∀ x, CenteredOrbit μ (orbitAction R) d x L →
        ‖adjMean (mixedWeight p (q t) N k) (mixedOp T (U t) N k) x‖ ≤
          (m:ℝ)^(-((k:ℝ) * γ / 4)) * ‖x‖ + 2 * (m:ℝ)^(-B) * L := by
  filter_upwards [hn, cutFactor_eventually (Nat.mul_pos hb hk) hC hγ c a K]
    with m hm hs
  obtain ⟨M, hM, hnet⟩ := hm
  obtain ⟨hN, hsmall, hβ⟩ := hs
  refine ⟨mixed_weights (fun j _ => hp j) (hq _) hN k, ?_⟩
  intro L hL x hx
  have h := mixed_bound hN (fun j _ => hp j) (hq (m % (b*k))) hc hmin
    (fun j _ => hT j) hnet (hdrop _ hN) (by positivity) hL (hβ M hM) hsmall hx k
    (U (m % (b*k)))
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m),
    show -(γ/4) * (k:ℝ) = -((k:ℝ) * γ / 4) by ring] at h
  exact h

end DependentRotations.Mixing
