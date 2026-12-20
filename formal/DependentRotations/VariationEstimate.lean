import DependentRotations.Approximation
import DependentRotations.Supremum

/-!
Direct entry point for two flags of subspaces. The operator norm estimate
for approximation to the intersection is an explicit input.
-/

noncomputable section
namespace DependentRotations
open Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {N k : ℕ} {ρ : ℝ}

theorem Chain.approx_operator {P Q K : ℕ → E →L[𝕜] E}
    (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N) {D : ℝ}
    (hD : variationFactor N ≤ D)
    (hclose : ∀ i ≤ N, ‖(P i * Q i)^k - K i‖ ≤ ρ^k) (v : E) :
    (∑ i ∈ range N, ‖K (i+1) v - K i v‖^2) / N ≤
      (2*D^(4*k)/N + 8*ρ^(2*k))*‖v‖^2 := by
  refine hp.approx_mean (y := fun i => K i v) (k := k) (v := v) hq hN hD ?_
  intro i hi
  rw [norm_sub_rev, ← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hclose i hi) (norm_nonneg v))

theorem projection_mean (L R K : ℕ → Submodule 𝕜 E)
    [∀ i, (L i).HasOrthogonalProjection] [∀ i, (R i).HasOrthogonalProjection]
    [∀ i, (K i).HasOrthogonalProjection]
    (hN : 0 < N)
    (hl : ∀ i j, i ≤ j → j ≤ N → L i ≤ L j)
    (hr : ∀ i j, i ≤ j → j ≤ N → R j ≤ R i)
    (hclose : ∀ i ≤ N,
      ‖((L i).starProjection * (R i).starProjection)^k - (K i).starProjection‖ ≤ ρ^k)
    (v : E) :
    (∑ i ∈ range N, ‖(K (i+1)).starProjection v - (K i).starProjection v‖^2) / N ≤
      (2*(3 + (Nat.clog 2 (N+1) : ℝ))^(4*k)/N + 8*ρ^(2*k))*‖v‖^2 :=
  (chain_of_nested L (Or.inl hl)).approx_operator (K := fun i => (K i).starProjection)
    (chain_of_nested R (Or.inr hr)) hN (manuscript_factor N) hclose v

end DependentRotations
