import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Basic

/-! A finite grid energy estimate; the weights in a stopped sum are not rescaled. -/

open scoped BigOperators

namespace DerivativeDecay.GridEnergy

variable {I J E : Type*} [Fintype J] [DecidableEq J] [SeminormedAddCommGroup E]
variable {p : I → ℝ} {g : I → J} {A : J → ℝ} {v : I → E} {δ : ℝ}

/-- Stronger local form: only the mass on `s`, not its complement, is used. -/
theorem sum_norm_sq_le_on (s : Finset I) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hmass : ∑ i ∈ s, p i ≤ 1)
    (hcell : ∀ j, (∑ i ∈ s with g i = j, p i) ≤ δ)
    (hamp : ∀ i ∈ s, ‖v i‖ ≤ A (g i)) :
    (∑ i ∈ s, p i * ‖v i‖) ^ 2 ≤ δ * ∑ j, A j ^ 2 := by
  have henergy : ∀ i ∈ s, 0 ≤ p i * ‖v i‖ ^ 2 :=
    fun i hi ↦ mul_nonneg (hp i hi) (sq_nonneg _)
  calc
    (∑ i ∈ s, p i * ‖v i‖) ^ 2
        ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, p i * ‖v i‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s hp henergy (by intro i _; ring)
    _ ≤ 1 * ∑ i ∈ s, p i * ‖v i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hmass (Finset.sum_nonneg henergy)
    _ = ∑ i ∈ s, p i * ‖v i‖ ^ 2 := one_mul _
    _ ≤ ∑ i ∈ s, p i * A (g i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hamp i hi))).2 (hamp i hi)) (hp i hi)
    _ = ∑ j, ∑ i ∈ s with g i = j, p i * A (g i) ^ 2 :=
      (Finset.sum_fiberwise s g (fun i ↦ p i * A (g i) ^ 2)).symm
    _ = ∑ j, (∑ i ∈ s with g i = j, p i) * A j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ j, δ * A j ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcell j) (sq_nonneg _)
    _ = δ * ∑ j, A j ^ 2 := (Finset.mul_sum ..).symm

/-- Triangle inequality gives the same bound for the norm of the vector sum. -/
theorem norm_sum_sq_le_on [NormedSpace ℝ E] (s : Finset I) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hmass : ∑ i ∈ s, p i ≤ 1)
    (hcell : ∀ j, (∑ i ∈ s with g i = j, p i) ≤ δ)
    (hamp : ∀ i ∈ s, ‖v i‖ ≤ A (g i)) :
    ‖∑ i ∈ s, p i • v i‖ ^ 2 ≤ δ * ∑ j, A j ^ 2 := by
  have htriangle : ‖∑ i ∈ s, p i • v i‖ ≤ ∑ i ∈ s, p i * ‖v i‖ := by
    refine (norm_sum_le s (fun i ↦ p i • v i)).trans_eq ?_
    exact Finset.sum_congr rfl fun i hi ↦ by rw [norm_smul, Real.norm_of_nonneg (hp i hi)]
  exact ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans htriangle)).2 htriangle).trans
    (sum_norm_sq_le_on s hp hmass hcell hamp)

variable [Fintype I]

/-- Stopping restricts the sum and cell hypotheses, but not the original weights. -/
theorem stopped_sum_norm_sq_le (s : Finset I) (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i ≤ 1)
    (hcell : ∀ j, (∑ i ∈ s with g i = j, p i) ≤ δ)
    (hamp : ∀ i ∈ s, ‖v i‖ ≤ A (g i)) :
    (∑ i ∈ s, p i * ‖v i‖) ^ 2 ≤ δ * ∑ j, A j ^ 2 :=
  sum_norm_sq_le_on s (fun i _ ↦ hp i)
    ((Finset.sum_le_univ_sum_of_nonneg hp).trans hmass) hcell hamp

theorem stopped_norm_sum_sq_le [NormedSpace ℝ E] (s : Finset I)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i ≤ 1)
    (hcell : ∀ j, (∑ i ∈ s with g i = j, p i) ≤ δ)
    (hamp : ∀ i ∈ s, ‖v i‖ ≤ A (g i)) :
    ‖∑ i ∈ s, p i • v i‖ ^ 2 ≤ δ * ∑ j, A j ^ 2 :=
  norm_sum_sq_le_on s (fun i _ ↦ hp i)
    ((Finset.sum_le_univ_sum_of_nonneg hp).trans hmass) hcell hamp

/-- Full finite index set. -/
theorem sum_norm_sq_le (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i ≤ 1)
    (hcell : ∀ j, (∑ i with g i = j, p i) ≤ δ)
    (hamp : ∀ i, ‖v i‖ ≤ A (g i)) :
    (∑ i, p i * ‖v i‖) ^ 2 ≤ δ * ∑ j, A j ^ 2 :=
  stopped_sum_norm_sq_le Finset.univ hp hmass hcell (fun i _ ↦ hamp i)

theorem norm_sum_sq_le [NormedSpace ℝ E] (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i ≤ 1)
    (hcell : ∀ j, (∑ i with g i = j, p i) ≤ δ)
    (hamp : ∀ i, ‖v i‖ ≤ A (g i)) :
    ‖∑ i, p i • v i‖ ^ 2 ≤ δ * ∑ j, A j ^ 2 :=
  stopped_norm_sum_sq_le Finset.univ hp hmass hcell (fun i _ ↦ hamp i)

end DerivativeDecay.GridEnergy
