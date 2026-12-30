module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# The least total index of any integer grid point of bounded multiplicity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WheelBound

open Finset
open scoped Classical

namespace Load

variable {σ : Type*} [Fintype σ] {r : ℕ}

def cost (r n : ℕ) : ℕ := ∑ j ∈ range n, j / r

theorem below (a : σ → ℕ) (h : ∀ k, #{i | a i = k} ≤ r) (k : ℕ) :
    #{i | a i < k} ≤ k * r := by
  let t (j : ℕ) := univ.filter (fun i => a i = j)
  have hs : (univ : Finset σ).filter (fun i => a i < k) ⊆ (range k).biUnion t := by
    intro i hi
    exact mem_biUnion.mpr ⟨a i, mem_range.mpr (mem_filter.mp hi).2,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  exact (card_le_card hs).trans (by
    simpa using card_biUnion_le_card_mul (range k) t r (fun j _ => h j))

theorem layer (n d : ℕ) :
    (∑ j ∈ range n, if j < d then (1 : ℕ) else 0) = min n d := by
  have h : (range n).filter (fun j => j < d) = range (min n d) := by
    ext j
    simp [lt_min_iff]
  rw [← card_filter, h, card_range]

theorem count (a : σ → ℕ) (h : ∀ k, #{i | a i = k} ≤ r)
    (hr : 0 < r) (k : ℕ) :
    #{j ∈ range (Fintype.card σ) | k < j / r} ≤ #{i | k < a i} := by
  let n := Fintype.card σ
  have hs := below a h (k+1)
  have h1 := card_filter_add_card_filter_not (s := univ) (fun i => a i < k+1)
  have h2 := card_filter_add_card_filter_not (s := range n) (fun j => j / r < k+1)
  have h3 : #{j ∈ range n | j / r < k+1} = min n ((k+1)*r) := by
    simp_rw [Nat.div_lt_iff_lt_mul hr, card_filter]
    exact layer n _
  rw [h3, card_range] at h2
  simp only [Nat.not_lt, Nat.succ_le_iff, card_univ] at h1 h2
  change #{j ∈ range n | k < j / r} ≤ _
  change _ + _ = n at h1
  omega

theorem least (a : σ → ℕ) (h : ∀ k, #{i | a i = k} ≤ r)
    (hr : 0 < r) : cost r (Fintype.card σ) ≤ ∑ i, a i := by
  let n := Fintype.card σ
  calc
    cost r (Fintype.card σ) =
        ∑ k ∈ range n, #{j ∈ range n | k < j / r} := by
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [layer, min_eq_right ((Nat.div_le_self j r).trans (mem_range.mp hj).le)]
    _ ≤ ∑ k ∈ range n, #{i | k < a i} := sum_le_sum (fun k _ => count a h hr k)
    _ ≤ ∑ i, a i := by
      simp_rw [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      rw [layer]
      exact min_le_right _ _

end Load

end WheelBound

end
end CommutingLifts
