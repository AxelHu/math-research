module
public import PriceTriangle.Phase

/-!
# Collecting a finite family of subspace charges into a flag

A cut of integer weight n and charged subspace W can be represented by
a flag with n copies of W. Combining these flags proves the greedy
rank estimate directly, with no tie-breaking assumptions.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle.Flag
open Finset Module

variable {K V J : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A single subspace with integer weight n. -/
def block (W : Submodule K V) (n : ℕ) : Flag K V where
  atLevel k := if k = 0 then ⊤ else if k ≤ n then W else ⊥
  zero := by simp
  anti := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

theorem mem_block {W : Submodule K V} {x : V} (n : ℕ) (h : x ∈ W) :
    x ∈ block W n n := by
  change x ∈ if n = 0 then ⊤ else if n ≤ n then W else ⊥
  split_ifs <;> first | trivial | omega

theorem block_cost (W : Submodule K V) (n N : ℕ) :
    (block W n).cost N ≤ n * finrank K W := by
  have h : (block W n).cost N = min n N * finrank K W := by
    induction N with
    | zero => simp [cost]
    | succ N ih =>
      rw [cost, sum_range_succ]
      change (block W n).cost N +
          finrank K ↥(if N+1 = 0 then (⊤ : Submodule K V) else if N+1 ≤ n then W else ⊥) = _
      rw [ih, ite_eq_right (by omega)]
      by_cases hs : N+1 ≤ n
      · rw [ite_eq_left hs, min_eq_right hs, min_eq_right (by omega : N ≤ n), Nat.succ_mul]
      · rw [ite_eq_right hs, min_eq_left (by omega : n ≤ N), min_eq_left (by omega : n ≤ N+1)]
        simp
  rw [h]
  exact Nat.mul_le_mul_right _ (min_le_left _ _)

variable [FiniteDimensional K V]

/-- A common descending flag covering all membership charges. -/
theorem collect (W : J → Submodule K V) (m : J → ℕ) (s : Finset J) (N : ℕ) :
    ∃ P : Flag K V, P.cost N ≤ ∑ j ∈ s, m j * finrank K (W j) ∧
      ∀ t ⊆ s, ∀ x : V, (∀ j ∈ t, x ∈ W j) → x ∈ P (min N (∑ j ∈ t, m j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨block ⊥ 0, ?_, ?_⟩
    · simpa using block_cost (K := K) (V := V) ⊥ 0 N
    intro t ht x _
    have he := Finset.subset_empty.mp ht
    simp [he,block]
  | @insert j s hj ih =>
    obtain ⟨P,hP,hmem⟩ := ih
    refine ⟨(block (W j) (m j)).combine P N, ?_, ?_⟩
    · rw [sum_insert hj]
      exact (combine_cost _ _ _).trans (Nat.add_le_add (block_cost _ _ _) hP)
    intro t ht x hx
    by_cases hjt : j ∈ t
    · have hs : t.erase j ⊆ s := Finset.subset_insert_iff.mp ht
      have h₁ := mem_block (m j) (hx j hjt)
      have h₂ := hmem _ hs x (fun i hi => hx i (mem_of_mem_erase hi))
      apply mem_combine _ _ (min_le_left _ _) _ h₁ h₂
      have he := add_sum_erase t m hjt
      omega
    · have hs := (Finset.subset_insert_iff_of_notMem hjt).mp ht
      have h₁ : x ∈ block (W j) (m j) 0 := by rw [Flag.zero]; trivial
      exact mem_combine _ _ (min_le_left _ _) (by omega) h₁ (hmem _ hs x hx)

end PhasePrices.Triangle.Flag
