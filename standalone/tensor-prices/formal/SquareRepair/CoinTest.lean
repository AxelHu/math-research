module
public import SquareRepair.Cube

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

variable {K I J : Type*} [Field K] [Fintype I] [DecidableEq I]

/-- Bound an exponential moment of the number of prescribed observations met. -/
theorem count_matches [DecidableEq K]
    (A : (I → K) →ₗ[K] (J → K)) (S : Finset J) (z : J → K)
    (hT : ∀ T ⊆ S, finrank K (LinearMap.ker (coords A T)) ≤ S.card - T.card) :
    (∑ x : I → Bool, ∏ j ∈ S, ((if A (bits x) j = z j then (1 : ℝ) else 0) + 1))
      ≤ 3 ^ S.card := by
  classical
  have hR : (3 : ℝ) ^ S.card = ∏ _j ∈ S, (1 + 2 : ℝ) := by
    rw [prod_const]; norm_num
  rw [hR, prod_add]
  simp only [prod_add, prod_const, prod_boole, one_pow, one_mul, mul_one]
  rw [sum_comm]
  refine sum_le_sum fun T h => ?_
  have ht := mem_powerset.mp h
  rw [sum_boole, card_sdiff_of_subset ht]
  let D := univ.filter (fun x : I → Bool => ∀ j ∈ T, A (bits x) j = z j)
  have hcard := cube_fibre A T z D fun x hx => (mem_filter.mp hx).2
  have hN := hcard.trans (Nat.pow_le_pow_right (by decide) (hT T ht))
  exact_mod_cast hN

/-- A failed observation costs a factor of two. -/
def test [DecidableEq K] (z y : K) : ℝ := if y = z then 1 else 1 / 2

omit [Field K] in
lemma test_pos [DecidableEq K] (z y : K) : 0 < test z y := by
  unfold test; split <;> norm_num

omit [Field K] in
lemma test_le_one [DecidableEq K] (z y : K) : test z y ≤ 1 := by
  unfold test; split <;> norm_num

/-- Fair binary inputs have small exponential affinity with any point,
uniformly over the field, the affine shift, and the number of extra tests. -/
theorem cube_moment [Fintype J] [DecidableEq K]
    (A : (I → K) →ₗ[K] (J → K)) (hA : Function.Injective A) (z : J → K) :
    (∑ x : I → Bool, ∏ j, test (z j) (A (bits x) j)) ≤ (3 / 2 : ℝ) ^ Fintype.card I := by
  classical
  obtain ⟨S, hS, hT⟩ := pivot_rows A hA
  calc
    _ ≤ ∑ x : I → Bool, ∏ j ∈ S, test (z j) (A (bits x) j) := by
      apply sum_le_sum
      intro x _
      exact prod_le_prod_of_subset_of_le_one₀ (subset_univ S)
        (fun _ _ => (test_pos _ _).le) (fun _ _ _ => test_le_one _ _)
    _ = (∑ x : I → Bool, ∏ j ∈ S, ((if A (bits x) j = z j then (1 : ℝ) else 0) + 1))
          / (2 : ℝ) ^ S.card := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [← div_eq_mul_inv, ← prod_const, ← prod_div_distrib]
      apply prod_congr rfl
      intro j _
      unfold test; split <;> norm_num
    _ ≤ _ := by
      rw [← hS, div_pow]
      exact div_le_div_of_nonneg_right (count_matches A S z hT) (by positivity)

end
end PhasePrices.SquareRepair
