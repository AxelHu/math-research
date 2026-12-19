import Mathlib.Data.ENNReal.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-! The rank-one specialization of the price formula: the largest
rank-zero invariant kernel or the whole space attains the minimum.
The analytic dimension formula itself is not a hypothesis-free result
of this lemma. -/

open Set

namespace ResonantClocks.ScalarPrice

variable {V : Type*} [Preorder V] [OrderTop V]

/-- For a nonconstant scalar map the top rank is one, while the largest
rank-zero choice is the annihilator of all rows. -/
theorem minimum_attained (rank : V → ℕ) (q : V → ℝ) (u : V)
    (rank_top : rank ⊤=1) (rank_u : rank u=0)
    (kernel : ∀ v, rank v=0 → v≤u)
    (nonnegative : ∀ v, 0≤q v) (quotient_anti : Antitone q) (top_price : q ⊤=0) :
    ∃ v₀, ((rank v₀:ℝ)+q v₀ = min 1 (q u)) ∧
      (∀ v, (rank v₀:ℝ)+q v₀ ≤ (rank v:ℝ)+q v) := by
  have lower (v : V) : min 1 (q u) ≤ (rank v:ℝ)+q v := by
    by_cases h : rank v=0
    · rw [h,Nat.cast_zero,zero_add]
      exact (min_le_right _ _).trans (quotient_anti (kernel v h))
    · have one : (1:ℝ) ≤ (rank v:ℝ) := by exact_mod_cast (show 1≤rank v by omega)
      linarith [min_le_left (1:ℝ) (q u),nonnegative v]
  rcases le_total (1:ℝ) (q u) with h|h
  · refine ⟨⊤,?_,fun v => ?_⟩
    · rw [rank_top,Nat.cast_one,top_price,add_zero,min_eq_left h]
    · simpa only [rank_top,Nat.cast_one,top_price,add_zero,min_eq_left h] using lower v
  · refine ⟨u,?_,fun v => ?_⟩
    · rw [rank_u,Nat.cast_zero,zero_add,min_eq_right h]
    · simpa only [rank_u,Nat.cast_zero,zero_add,min_eq_right h] using lower v

end ResonantClocks.ScalarPrice
