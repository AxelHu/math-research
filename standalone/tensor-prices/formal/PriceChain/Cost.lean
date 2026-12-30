module
public import PriceChain.Family

@[expose] public section

/-!
# The minimum cost of a component permutation

The lower bound applies to every edge individually. It also bounds
the largest possible weight per alphabet symbol, when components
have nonnegative weights preserved by the permutation.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    {I : Type*} [Fintype I]

structure CostBound (ξ : K) (A B : Family K n) (M : ℕ) : Prop where
  fixed : ∀ x, Edge p ξ A B x x → M ≤ x.cost
  moving : ∀ x y, Edge p ξ A B x y → M ≤ 2 * x.cost ∧ M ≤ 2 * y.cost

variable {p} {ξ : K} {A B : Family K n} {M m : ℕ}

omit [DecidableEq K] in
theorem CostBound.lower (h : CostBound p ξ A B M) (hs : Within p ξ A B m) : M ≤ m := by
  obtain ⟨J,a,b,v,σ,he,hm⟩ := hs
  obtain ⟨i⟩ := b
  specialize he i
  by_cases hi : i = σ i
  · rw [← hi] at he
    exact (h.fixed _ he).trans ((single_le_sum (f := fun j => (v j).cost)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hm)
  have hm' := (two_entries (fun j => (v j).cost) hi).trans hm
  have hh := h.moving _ _ he
  omega

omit [DecidableEq K] in
theorem CostBound.weight (h : CostBound p ξ A B M) (v : I → Entry K) (σ : Equiv.Perm I)
    (he : ∀ i, Edge p ξ A B (v i) (v (σ i))) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i ≤ 1) (hinv : ∀ i, w (σ i) = w i) (i : I) :
    (M : ℝ) * w i ≤ (v i).cost := by
  classical
  specialize he i
  by_cases hi : i = σ i
  · rw [← hi] at he
    have ht : w i ≤ 1 := (single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans hs
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) ht).trans
      (Nat.cast_le.mpr (h.fixed _ he))
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
    (subset_univ ({i,σ i} : Finset I)) (fun j _ _ => hw j)
  have ht : 2 * w i ≤ 1 := by
    simpa [hi,hinv,two_mul] using hh.trans hs
  have hu : (M : ℝ) ≤ 2 * ((v i).cost : ℝ) := by exact_mod_cast (h.moving _ _ he).1
  calc
    _ ≤ 2 * ((v i).cost : ℝ) * w i := mul_le_mul_of_nonneg_right hu (hw i)
    _ = ((v i).cost : ℝ) * (2 * w i) := by rw [mul_comm (2 : ℝ),mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) ht

abbrev binaryPrice (K : Type*) [Fintype K] (n : ℕ) : ℕ :=
  min (Fintype.card K ^ (n * (n-1) / 2)) (2 * Fintype.card K ^ (n-1))

theorem binary_cost [CharP K 2] (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    CostBound p ξ (base K n) (twist K n) (binaryPrice K n) := by
  constructor
  · intro x hx
    have hh := fixed_rows ((auxiliary_iff hξ).mp hx)
    exact (min_le_left _ _).trans (Nat.pow_le_pow_right Fintype.card_pos
      (hh.trans (stableRows K x.phase).finrank_le))
  intro x y h
  have hh := moving_rows ((auxiliary_iff hξ).mp h)
  exact ⟨(min_le_right _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      Fintype.card_pos (hh.1.trans (stableRows K x.phase).finrank_le))),
    (min_le_right _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      Fintype.card_pos (hh.2.trans (stableRows K y.phase).finrank_le)))⟩

theorem nonsquare_cost {ν : K} (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤)
    (hn : 0 < n) (hv : ¬ IsSquare ν) :
    CostBound p ξ (base K n) (ν • base K n) (2 * Fintype.card K ^ n) := by
  constructor
  · exact fun _ h => False.elim (nonsquare_rows_fixed hn hv ((auxiliary_iff hξ).mp h))
  intro x y h
  have hh := nonsquare_rows_moving hn hv ((auxiliary_iff hξ).mp h)
  exact ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      Fintype.card_pos (hh.1.trans (stableRows K x.phase).finrank_le)),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      Fintype.card_pos (hh.2.trans (stableRows K y.phase).finrank_le))⟩

theorem binary_iff [CharP K 2] (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤) :
    Within p ξ (base K n) (twist K n) m ↔ binaryPrice K n ≤ m := by
  refine ⟨(binary_cost hξ).lower,?_⟩
  intro hm
  rcases min_le_iff.mp hm with h|h
  · exact ((one_iff hξ).mpr le_rfl).family h
  exact ((two_iff hξ).mpr le_rfl).family h

theorem nonsquare_iff {ν : K} (hξ : Algebra.adjoin (ZMod p) ({ξ} : Set K) = ⊤)
    (hn : 0 < n) (hv : ¬ IsSquare ν) :
    Within p ξ (base K n) (ν • base K n) m ↔ 2 * Fintype.card K ^ n ≤ m :=
  ⟨(nonsquare_cost hξ hn hv).lower,((nonsquare_two_iff hξ hn hv).mpr le_rfl).family⟩

end
end PhasePrices.Chain
