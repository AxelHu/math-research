import ProductFibres.ScaleRadius
import Mathlib.Data.Finset.Max

/-! Discrete budgets. Priorities may tie, or be chosen after the retained measure.
Each step of the recursion uses one scale slot. -/
noncomputable section
namespace ProductFibres.Layers
open Finset

variable {I : Type*} [Fintype I]

def spent (n : I → ℕ) (u : I → ℝ) : ℝ := ∑ i, (n i : ℝ) * u i

def slots (order n : I → ℕ) (i : I) : ℕ :=
  ∑ j, if order j ≤ order i then n j else 0

def elapsed (order : I → ℕ) (width : I → ℝ) (i : I) : ℝ :=
  ∑ j, if order j ≤ order i then width j else 0

/-- Remove an earliest occupied slot. All remaining active constraints lose
exactly one slot of elapsed time, including those at the same priority. -/
theorem peel (order n : I → ℕ) (u : I → ℝ) (hn : 0 < ∑ i, n i) :
    ∃ i : I, ∃ m : I → ℕ, 0 < n i ∧ (∑ j, n j) = (∑ j, m j) + 1 ∧
      spent n u = u i + spent m u ∧ (∀ j, m j ≤ n j) ∧
      ∀ j, 0 < n j ∨ 0 < m j → slots order n j = slots order m j + 1 := by
  classical
  let S := univ.filter (fun i => 0 < n i)
  have hs : S.Nonempty := by
    by_contra h
    have hz : ∀ i, n i = 0 := fun i => Nat.eq_zero_of_not_pos fun hi =>
      h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    simp [hz] at hn
  obtain ⟨i,hi,first⟩ := exists_min_image S order hs
  have hi' := (mem_filter.mp hi).2
  let m : I → ℕ := fun j => n j - if i = j then 1 else 0
  have split (j : I) : n j = m j + if i = j then 1 else 0 := by
    by_cases e : i = j
    · subst j
      simp only [m,if_true]
      omega
    · simp [m,e]
  refine ⟨i,m,hi',?_,?_,fun j => Nat.sub_le _ _,?_⟩
  · calc
      _ = ∑ j, (m j + if i = j then 1 else 0) :=
        sum_congr rfl fun j _ => split j
      _ = _ := by simp [sum_add_distrib]
  · unfold spent
    calc
      _ = ∑ j, ((m j : ℝ) * u j + if i = j then u j else 0) := by
        apply sum_congr rfl
        intro j _
        rw [split j]
        by_cases e : i = j <;> simp [e,add_mul]
      _ = _ := by simp [sum_add_distrib,add_comm]
  · intro j hx
    have hj : 0 < n j := hx.elim id fun hm => by rw [split j]; omega
    have hij := first j (mem_filter.mpr ⟨mem_univ _,hj⟩)
    unfold slots
    calc
      _ = ∑ k, ((if order k ≤ order j then m k else 0) +
          if i = k then 1 else 0) := by
        apply sum_congr rfl
        intro k _
        by_cases e : i = k
        · subst k
          rw [split i]
          simp [hij]
        · rw [split k]
          simp [e]
      _ = _ := by simp [sum_add_distrib]

end ProductFibres.Layers
