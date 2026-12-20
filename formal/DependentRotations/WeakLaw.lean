import DependentRotations.WeakIteration

/-!
# Probability averages of inverse word operators

A draw is an arbitrary finite choice. Its probabilities need not arise
from independent letters. In a concatenation the outside word acts first
on taking the inverse, with the inside marginal on the left of the mean.
-/

noncomputable section
namespace DependentRotations.Mixing
open Finset MeasureTheory

variable {U V : Type*} [Fintype U] [Fintype V]

structure Weights (p : U → ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ p u
  total : ∑ u, p u = 1

def pairWeight (p : U → ℝ) (q : V → ℝ) (a : U × V) : ℝ := p a.1 * q a.2

theorem Weights.pair {p : U → ℝ} {q : V → ℝ} (hp : Weights p) (hq : Weights q) :
    Weights (pairWeight p q) := by
  refine ⟨fun a => mul_nonneg (hp.nonneg _) (hq.nonneg _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [pairWeight, ← mul_sum, hq.total, mul_one, hp.total]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Mean adjoint, expressed using the inverses of orthogonal operators. -/
def adjMean (p : U → ℝ) (T : U → E ≃ₗᵢ[ℝ] E) (x : E) : E :=
  ∑ u, p u • (T u).symm x

theorem Weights.contract {p : U → ℝ} (hp : Weights p)
    (T : U → E ≃ₗᵢ[ℝ] E) (x : E) : ‖adjMean p T x‖ ≤ ‖x‖ := by
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
    abs_of_nonneg (hp.nonneg _), ← sum_mul, hp.total, one_mul]

/-- The first draw in the pair acts on the outside of the second one. -/
def pairOp (T : U → E ≃ₗᵢ[ℝ] E) (S : V → E ≃ₗᵢ[ℝ] E) (a : U × V) : E ≃ₗᵢ[ℝ] E :=
  (S a.2).trans (T a.1)

theorem adjMean_pair (p : U → ℝ) (q : V → ℝ) (T : U → E ≃ₗᵢ[ℝ] E)
    (S : V → E ≃ₗᵢ[ℝ] E) (x : E) :
    adjMean (pairWeight p q) (pairOp T S) x = adjMean q S (adjMean p T x) := by
  unfold adjMean
  rw [Fintype.sum_prod_type_right]
  refine sum_congr rfl ?_
  intro v _
  rw [map_sum, smul_sum]
  refine sum_congr rfl ?_
  intro u _
  rw [map_smul, smul_smul, mul_comm (q v) (p u)]
  rfl

variable {G : Type*} [MeasurableSpace G] {μ : Measure G}
  {R : G → E ≃ₗᵢ[ℝ] E} {d : G → G → ℝ} {L : ℝ} [CompleteSpace E]

theorem Weights.preserves {p : U → ℝ} (hp : Weights p)
    {T : U → E ≃ₗᵢ[ℝ] E} (ht : ∀ u, Normalizes μ R d (T u).symm) (hL : 0 ≤ L) :
    Preserves μ R d L (adjMean p T) := by
  intro x hx
  exact CenteredOrbit.weighted univ (fun u _ => hp.nonneg u)
    hp.total (fun u => (T u).symm x) (fun u _ => (ht u).preserve hx hL)

end DependentRotations.Mixing
