module
public import CommutingLifts.TruncatedFlagsSlot

/-!
# A product of selected minors at the extreme complete degree
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace TruncatedFlags

open Finset
open scoped Classical

namespace Cut

variable {I : Type*} [Fintype I] (v : I → Row) (l : I → ℕ) (θ : ℕ)

def selected := ∑ i, (v i).size
def limit (k : ℕ) := θ * k + ∑ i, (l i - θ)

def coeff (d : ℕ) : ℤ :=
  if ∑ i, (v i).load = d then ∏ i, (v i).value else 0

def fits := ∀ i, (v i).fits (l i)

theorem price_eq : (∑ i, (v i).price (l i) θ) = limit l θ (selected v) := by
  simp only [Row.price, limit, selected, sum_add_distrib, mul_sum]

theorem top (hs : fits v l) :
    coeff v (limit l θ (selected v)) = ∏ i, (v i).top (l i) θ := by
  rw [← price_eq]
  by_cases h : ∀ i, (v i).load = (v i).price (l i) θ
  · rw [coeff, ite_eq_left (sum_congr rfl fun i _ => h i)]
    exact prod_congr rfl fun i _ => by simp [Row.top, h i]
  have zero : ∏ i, (v i).top (l i) θ = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [Row.top, hi])
  rw [zero, coeff]
  split
  · rename_i heq
    by_contra nz
    have ne : ∀ i, (v i).value ≠ 0 :=
      fun i hi => nz (prod_eq_zero (mem_univ i) hi)
    have le := fun i => (v i).estimate (hs i) (ne i) θ
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (sum_lt_sum (fun i _ => le i)
      ⟨i, mem_univ i, lt_of_le_of_ne (le i) hi⟩).ne heq
  · rfl

theorem above (hs : fits v l) {d : ℕ} (h : limit l θ (selected v) < d) : coeff v d = 0 := by
  rw [← price_eq] at h
  rw [coeff]
  split
  · rename_i heq
    by_contra nz
    have ne : ∀ i, (v i).value ≠ 0 :=
      fun i hi => nz (prod_eq_zero (mem_univ i) hi)
    have bound := sum_le_sum (s := univ) fun i _ => (v i).estimate (hs i) (ne i) θ
    exact h.not_ge (heq ▸ bound)
  · rfl

/-- If the smallest chosen row has length at least θ and all remaining
rows have length at most θ, the limit is the actual top partial sum. -/
theorem partial_eq (s : Finset I) (high : ∀ i ∈ s, θ ≤ l i)
    (low : ∀ i ∉ s, l i ≤ θ) : limit l θ s.card = ∑ i ∈ s, l i := by
  have cut : ∑ i, (l i - θ) = ∑ i ∈ s, (l i - θ) :=
    (sum_subset (subset_univ s) fun i _ hi => Nat.sub_eq_zero_of_le (low i hi)).symm
  unfold limit
  have constant : s.card * θ = ∑ _i ∈ s, θ := by simp
  rw [cut, mul_comm, constant, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => Nat.add_sub_of_le (high i hi)

end Cut

end TruncatedFlags

end
end CommutingLifts
