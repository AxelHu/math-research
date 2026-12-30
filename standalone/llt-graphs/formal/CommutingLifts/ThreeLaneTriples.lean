module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FinCases

/-!
# Counting the possible common roots of a cubic and a monic polynomial
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

abbrev Color := Fin 3
abbrev Load := Color → ℕ

def size (D : Load) := ∑ i, D i
def bit (K : Finset Color) (i : Color) := if i ∈ K then 1 else 0

namespace Roots

variable {D : Load} {K : Finset Color} {k : ℕ}

theorem sum3 (D : Load) : size D = D 0 + D 1 + D 2 := Fin.sum_univ_three D

theorem two_le_size {i j : Color} (hne : i ≠ j) : D i + D j ≤ size D := by
  rw [sum3]
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

theorem le_size (D : Load) (i : Color) : D i ≤ size D := by
  rw [sum3]
  fin_cases i <;> simp <;> omega

theorem other_sum (D : Load) {i j u : Color} (h₁ : i ≠ j) (h₂ : i ≠ u)
    (h₃ : j ≠ u) : size D = D i + D j + D u := by
  rw [sum3]
  fin_cases i <;> fin_cases j <;> fin_cases u <;> simp_all <;> omega

theorem third {i j : Color} (h : i ≠ j) : ∃ u : Color, i ≠ u ∧ j ≠ u := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

def common (K : Finset Color) (D : Load) := K.filter fun c => 0 < D c

/-- The support bounds used in the elimination. Leaving the total on the
right avoids truncated subtraction in the small-degree cases. -/
structure Bound (K : Finset Color) (D : Load) (k : ℕ) : Prop where
  degree : 0 < size D
  index : k < #K
  cap : ∀ i, D i + 1 ≤ size D + (if k = 0 then bit K i else 0)
  last : #K = k+1 → ∀ i ∈ K, 0 < D i

theorem direct (h : k < #(common K D)) : Bound K D k := by
  have hsub : common K D ⊆ K := filter_subset _ _
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt h)
  have hp := (mem_filter.mp hi).2
  refine ⟨lt_of_lt_of_le hp (le_size D i), h.trans_le (card_le_card hsub), ?_, ?_⟩
  · intro j
    by_cases h0 : k = 0
    · rw [ite_eq_left h0]
      by_cases hj : j ∈ K
      · rw [bit, ite_eq_left hj]
        exact Nat.add_le_add_right (le_size D j) 1
      · have hji : j ≠ i := fun eq => hj (eq ▸ hsub hi)
        have := two_le_size (D := D) hji
        omega
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < #(common K D) by omega)
      have hpos := (mem_filter.mp ha).2
      by_cases hja : j ≠ a
      · have := two_le_size (D := D) hja
        omega
      · have hpos' := (mem_filter.mp hb).2
        have := two_le_size (D := D) hab
        simp only [ne_eq, not_not] at hja
        rw [hja]
        omega
  · intro hlast j hj
    have he := eq_of_subset_of_card_le hsub (by omega)
    exact (mem_filter.mp (show j ∈ common K D from he.symm ▸ hj)).2

theorem two_support (h : ∀ i, D i + 1 ≤ size D) :
    1 < #(common univ D) := by
  rw [one_lt_card_iff]
  by_contra! bad
  have h1 : D 0 = 0 ∨ D 1 = 0 := by
    by_contra! h'
    exact (show (0 : Color) ≠ 1 by decide) (bad 0 1 (by simp [common]; omega) (by simp [common]; omega))
  have h2 : D 0 = 0 ∨ D 2 = 0 := by
    by_contra! h'
    exact (show (0 : Color) ≠ 2 by decide) (bad 0 2 (by simp [common]; omega) (by simp [common]; omega))
  have h3 : D 1 = 0 ∨ D 2 = 0 := by
    by_contra! h'
    exact (show (1 : Color) ≠ 2 by decide) (bad 1 2 (by simp [common]; omega) (by simp [common]; omega))
  have := sum3 D
  have h0 := h 0
  have h1' := h 1
  have h2' := h 2
  omega

theorem converse (h : Bound K D k) : k < #(common K D) := by
  have hk := h.index
  have hc : #K ≤ 3 := by simpa [Color] using card_le_univ K
  by_cases last : #K = k+1
  · have eq : common K D = K := filter_true_of_mem (fun i hi => h.last last i hi)
    rwa [eq]
  by_cases h0 : k = 0
  · rw [h0, card_pos]
    by_contra hn
    have hzero : ∀ j ∈ K, D j = 0 := by
      intro j hj
      by_contra ha
      exact hn ⟨j, mem_filter.mpr ⟨hj, Nat.pos_of_ne_zero ha⟩⟩
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (show 1 < #K by omega)
    obtain ⟨u, hiu, hju⟩ := third hij
    have hu := h.cap u
    have hnz := h.degree
    have he := other_sum D hij hiu hju
    have := hzero i hi
    have := hzero j hj
    by_cases huK : u ∈ K
    · have := hzero u huK
      omega
    · simp only [bit, ite_eq_right huK, ite_self] at hu
      omega
  have he : K = univ := eq_of_subset_of_card_le (subset_univ K) (by simp [Color]; omega)
  have hh := two_support (D := D) (fun i => by simpa [h0] using h.cap i)
  rw [he]
  omega

theorem support_iff : k < #(common K D) ↔ Bound K D k := ⟨direct, converse⟩

end Roots

end ThreeLane

end
end CommutingLifts
