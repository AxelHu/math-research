module
public import CommutingLifts.ModularDefectGlobal
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Passing from the usual Hessenberg function to actual indegree counts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


def previous (h : Fin n → ℕ) (j : ℕ) :=
  univ.filter fun i : Fin n => i.val < j ∧ j ≤ h i

def indegree (h : Fin n → ℕ) (j : ℕ) := (previous h j).card

variable {h : Fin n → ℕ}

theorem column_shape (h : Fin n → ℕ) : Shape n (indegree h) := by
  apply Shape.of_steps
  · simp [indegree,previous]
  intro i hi
  let x : Fin n := ⟨i,by omega⟩
  have he : previous h (i+1) ⊆ insert x (previous h i) := by
    intro j hj
    simp only [previous,mem_insert,mem_filter,mem_univ,true_and] at hj ⊢
    have : x.val = i := rfl
    omega
  exact (card_le_card he).trans (card_insert_le _ _)

theorem adjacent_iff (hm : Monotone h) {i j : Fin n} (he : i < j) :
    j.val ≤ h i ↔ j.val ≤ i.val + indegree h j.val := by
  unfold indegree
  constructor
  · intro e
    have hsub : Ico i j ⊆ previous h j.val := by
      intro x hx
      obtain ⟨g,k⟩ := mem_Ico.mp hx
      exact mem_filter.mpr ⟨mem_univ _,k,e.trans (hm g)⟩
    have := card_le_card hsub
    rw [Fin.card_Ico] at this
    omega
  · intro g
    by_contra! k
    have hsub : previous h j.val ⊆ Ioo i j := by
      intro x hx
      obtain ⟨l,r⟩ := (mem_filter.mp hx).2
      exact mem_Ioo.mpr ⟨lt_of_not_ge fun hi => k.not_ge (r.trans (hm hi)),l⟩
    have := card_le_card hsub
    rw [Fin.card_Ioo] at this
    omega

theorem of_indegree (hm : Monotone h) : original n (indegree h) = edges h := by
  funext i j
  by_cases h : i < j
  · simp [original,edges,h,adjacent_iff hm h]
  · simp [original,edges,h]

end Board

end ModularDefect

end
end CommutingLifts
