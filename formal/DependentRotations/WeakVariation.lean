import DependentRotations.WeakRate

/-!
# Weak fourth variation and the adjacent mean of approximate intersections

Inputs are two monotone families of orthogonal projections and a geometric
operator bound at a single depth. The error hypothesis can be supplied
separately by an angle estimate. The endpoint N = 1 uses depth zero.
-/

noncomputable section
namespace DependentRotations
open Finset WeakFourth

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {N : ℕ} {ρ : ℝ}

theorem Chain.power_operator {P Q K : ℕ → E →L[𝕜] E}
    (hp : Chain N P) (hq : Chain N Q) (hN : 0 < N) (hr : |ρ| < 1)
    (hclose : ∀ i ≤ N, ‖(P i * Q i)^depth N - K i‖ ≤ ρ^depth N) (v : E) :
    (∑ i ∈ range N, ‖K (i+1) v - K i v‖^2) / N ≤
      49152 * (N:ℝ)^(-exponent ρ)*‖v‖^2 := by
  refine hp.power_mean (y := fun i => K i v) (v := v) hq hN hr ?_
  intro i hi
  rw [norm_sub_rev, ← ContinuousLinearMap.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ v).trans
    (mul_le_mul_of_nonneg_right (hclose i hi) (norm_nonneg v))

theorem projection_power_mean (L R K : ℕ → Submodule 𝕜 E)
    [∀ i, (L i).HasOrthogonalProjection] [∀ i, (R i).HasOrthogonalProjection]
    [∀ i, (K i).HasOrthogonalProjection]
    (hN : 0 < N) (hr : |ρ| < 1)
    (hL : ∀ i j, i ≤ j → j ≤ N → L i ≤ L j)
    (hR : ∀ i j, i ≤ j → j ≤ N → R j ≤ R i)
    (hclose : ∀ i ≤ N,
      ‖((L i).starProjection * (R i).starProjection)^depth N - (K i).starProjection‖
        ≤ ρ^depth N)
    (v : E) :
    (∑ i ∈ range N, ‖(K (i+1)).starProjection v - (K i).starProjection v‖^2) / N ≤
      49152 * (N:ℝ)^(-exponent ρ)*‖v‖^2 :=
  (chain_of_nested L (Or.inl hL)).power_operator (K := fun i => (K i).starProjection)
    (chain_of_nested R (Or.inr hR)) hN hr hclose v

end DependentRotations
