import EntropyIncrements.GaussData

/-!
# A summable envelope for integer labels

Split the observed labels on the two sides of a fixed cell. On either
side the absolute distance is injective, so the sum is at most two.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

namespace Lattice

def kernel (j k : ℤ) : ℝ := exp (-|(j : ℝ) - k|)

theorem kernel_pos (j k : ℤ) : 0 < kernel j k := Real.exp_pos _

private theorem partial_row (s : Finset ℤ) (j : ℤ)
    (hi : Set.InjOn (fun k => (j-k).natAbs) ↑s) :
    ∑ k ∈ s, kernel j k ≤ 2 := by
  have h : 0 ≤ exp (-1) := (exp_pos _).le
  have hc : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  have hh : exp (-1) < 1 := by linarith
  calc
    _ = ∑ k ∈ s.image (fun k => (j-k).natAbs), exp (-1) ^ k := by
      rw [sum_image hi]
      refine sum_congr rfl fun k _ => ?_
      rw [← Real.exp_nat_mul, Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,mul_neg_one]
      rfl
    _ ≤ ∑' k : ℕ, exp (-1) ^ k := (summable_geometric_of_lt_one h hh).sum_le_tsum _
      (fun _ _ => pow_nonneg h _)
    _ ≤ 2 := by
      rw [tsum_geometric_of_lt_one h hh, ← one_div, div_le_iff₀ (by linarith)]
      linarith

theorem row (s : Finset ℤ) (j : ℤ) : ∑ k ∈ s, kernel j k ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not s (fun k => k ≤ j)]
  refine (add_le_add (partial_row _ j ?_) (partial_row _ j ?_)).trans (by norm_num)
  · intro x hx y hy he
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    dsimp only at he
    omega
  · intro x hx y hy he
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    dsimp only at he
    omega

end Lattice
end EntropySlopes.Gaussian
