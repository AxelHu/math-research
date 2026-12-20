import DependentRotations.WeakCopies

/-!
# A uniformly random cut of a dependent word

For each j, W j indexes the words of j blocks. A draw chooses a cut i
uniformly from 1 through N, then samples the two original marginals
independently. No factorization of a marginal is used.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset

abbrev Split (W : ℕ → Type*) (N : ℕ) :=
  (i : Fin N) × (W (i.val+1) × W (N - (i.val+1)))

variable {W : ℕ → Type*} [∀ j, Fintype (W j)] {N : ℕ}

def splitWeight (p : ∀ j, W j → ℝ) (N : ℕ) (a : Split W N) : ℝ :=
  (N:ℝ)⁻¹ * pairWeight (p (a.1.val+1)) (p (N - (a.1.val+1))) a.2

theorem split_weights {p : ∀ j, W j → ℝ} (hp : ∀ j ≤ N, Weights (p j))
    (hN : 0 < N) : Weights (splitWeight p N) := by
  have hpair (i : Fin N) : Weights (pairWeight (p (i.val+1)) (p (N - (i.val+1)))) :=
    (hp (i.val+1) i.isLt).pair (hp _ (Nat.sub_le N _))
  refine ⟨fun a => mul_nonneg (by positivity) ((hpair a.1).nonneg a.2), ?_⟩
  rw [Fintype.sum_sigma]
  simp only [splitWeight, ← mul_sum, (hpair _).total, mul_one, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr hN).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def prefixMean (p : ∀ j, W j → ℝ) (T : ∀ j, W j → E ≃ₗᵢ[ℝ] E) (j : ℕ) : E → E :=
  adjMean (p j) (T j)

def splitOp (T : ∀ j, W j → E ≃ₗᵢ[ℝ] E) (N : ℕ) (a : Split W N) : E ≃ₗᵢ[ℝ] E :=
  pairOp (T (a.1.val+1)) (T (N - (a.1.val+1))) a.2

theorem adjMean_split (p : ∀ j, W j → ℝ) (T : ∀ j, W j → E ≃ₗᵢ[ℝ] E) (N : ℕ) :
    adjMean (splitWeight p N) (splitOp T N) = cutMean N (prefixMean p T) := by
  funext x
  rw [adjMean, Fintype.sum_sigma, cutMean, average, ← Fin.sum_univ_eq_sum_range,
    smul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [prefixMean, prefixMean, ← adjMean_pair, adjMean, smul_sum]
  simp only [splitWeight, splitOp, smul_smul]

variable {V : Type*} [Fintype V]

/-- The full experiment, with k independent draws and a remainder. -/
def mixedWeight (p : ∀ j, W j → ℝ) (q : V → ℝ) (N k : ℕ) :=
  pairWeight (tupleWeight (splitWeight p N) k) q

def mixedOp (T : ∀ j, W j → E ≃ₗᵢ[ℝ] E) (B : V → E ≃ₗᵢ[ℝ] E) (N k : ℕ) :=
  pairOp (tupleOp (splitOp T N) k) B

theorem mixed_weights {p : ∀ j, W j → ℝ} {q : V → ℝ}
    (hp : ∀ j ≤ N, Weights (p j)) (hq : Weights q) (hN : 0 < N) (k : ℕ) :
    Weights (mixedWeight p q N k) :=
  ((split_weights hp hN).copies k).pair hq

theorem adjMean_mixed (p : ∀ j, W j → ℝ) (q : V → ℝ)
    (T : ∀ j, W j → E ≃ₗᵢ[ℝ] E) (B : V → E ≃ₗᵢ[ℝ] E) (N k : ℕ) (x : E) :
    adjMean (mixedWeight p q N k) (mixedOp T B N k) x =
      adjMean q B ((cutMean N (prefixMean p T))^[k] x) := by
  rw [mixedWeight, mixedOp, adjMean_copies_pair, adjMean_split]

end DependentRotations.Mixing
