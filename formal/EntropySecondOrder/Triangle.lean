import EntropySecondOrder.Splitting
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum

/-!
# Retention of a full triangle in the split observation

Every one-dimensional coefficient contributes unit squared mass across
its antidiagonal. Retaining a square in the output can only increase it.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
namespace Normal
open EntropyIncrements.Gauss.Correlated

variable (B : Pair)

theorem weight_sq (k l : ℕ) :
    weight B k l ^ 2 = (B.τ^2)^l * (B.ρ^2)^k * ((k+l).choose l:ℝ) := by
  have he : ((k+l).factorial:ℝ) / (k.factorial * (l.factorial:ℝ)) =
      ((k+l).choose l:ℝ) := by
    apply (div_eq_iff (by positivity)).mpr
    rw [← mul_assoc]
    exact_mod_cast (Nat.add_choose_mul_factorial_mul_factorial k l).symm
  rw [weight,mul_pow,mul_pow,div_pow,mul_pow,size_sq,size_sq,size_sq,he,
    ← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm k 2,mul_comm l 2]
  ring

theorem weight_zero (k : ℕ) : weight B k 0 = B.ρ^k := by
  simp [weight,(size_pos k).ne']

theorem weight_right (k : ℕ) :
    weight B k 1 ^ 2 = ((k:ℝ)+1) * (1-B.ρ^2) * (B.ρ^2)^k := by
  rw [weight_sq,pow_one,Nat.choose_one_right,show 1-B.ρ^2 = B.τ^2 by linarith only [B.unit]]
  push_cast
  ring

theorem weight_first (k : ℕ) :
    weight B 1 k ^ 2 = ((k:ℝ)+1) * B.ρ^2 * (1-B.ρ^2)^k := by
  rw [weight_sq,pow_one,add_comm 1 k,Nat.choose_succ_self_right,
    show 1-B.ρ^2 = B.τ^2 by linarith only [B.unit]]
  push_cast
  ring

theorem weight_row (n : ℕ) (b : ℕ → ℝ) :
    ∑ p ∈ antidiagonal n, (weight B p.2 p.1 * b (p.2+p.1))^2 = b n ^ 2 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  conv => rhs; rw [← one_mul (b n ^ 2),← one_pow n (M := ℝ),
    ← B.unit,add_comm (B.ρ^2),add_pow,sum_mul]
  apply sum_congr rfl
  intro k hk
  have hl : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  dsimp only
  rw [mul_pow,weight_sq,Nat.sub_add_cancel hl]

theorem square_retains (d : ℕ) (b : ℕ → ℝ) :
    ∑ i ∈ range (d+1), b i ^ 2 ≤
      ∑ l ∈ range (d+1), ∑ k ∈ range (d+1), (weight B k l * b (k+l))^2 := by
  let F := fun p : ℕ × ℕ => (weight B p.2 p.1 * b (p.2+p.1))^2
  have h : (↑(range (d+1)) : Set ℕ).PairwiseDisjoint antidiagonal := by
    intro i _ j _ hn
    apply disjoint_left.mpr
    intro p hi hj
    exact hn ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have hs : (range (d+1)).biUnion antidiagonal ⊆ range (d+1) ×ˢ range (d+1) := by
    intro p hp
    obtain ⟨i,hi,he⟩ := mem_biUnion.mp hp
    rw [mem_range] at hi
    rw [mem_antidiagonal] at he
    simp only [mem_product,mem_range]
    omega
  have H := sum_le_sum_of_subset_of_nonneg (f := F) hs (fun _ _ _ => sq_nonneg _)
  rw [sum_biUnion h,sum_product] at H
  simpa only [F,weight_row] using H

end Normal
end EntropySecondOrder
