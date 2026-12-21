import CutOverlaps.BookScale

/-! A finite greedy cover in a directed relation.
Each new element is prepended to the list. No symmetry
or transitivity of the relation is required. -/

namespace CutOverlaps.Dictionary

theorem greedy {X : Type*} (eligible : X → Prop) (free : X → X → Prop) (m : ℕ)
    (block : ∀ x : Fin m → X, (∀ i, eligible (x i)) →
      (∀ i j, i < j → free (x i) (x j)) → False) :
    ∃ k : ℕ, k < m ∧ ∃ x : Fin k → X, (∀ i, eligible (x i)) ∧
      ∀ a, eligible a → ∃ i, ¬free a (x i) := by
  classical
  by_contra! no
  have build (k : ℕ) (le : k ≤ m) : ∃ x : Fin k → X, (∀ i, eligible (x i)) ∧
      (∀ i j, i < j → free (x i) (x j)) := by
    induction k with
    | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨x,h,low⟩ := ih (by omega)
      obtain ⟨a,ok,small⟩ := no k le x h
      refine ⟨Fin.cons a x,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ok
        | succ i => simpa using h i
      intro i j lt
      cases j using Fin.cases with
      | zero => exact False.elim ((not_lt_of_ge (Fin.zero_le _)) lt)
      | succ j =>
        cases i using Fin.cases with
        | zero => simpa using small j
        | succ i => simpa using low i j (Fin.succ_lt_succ_iff.mp lt)
  obtain ⟨x,h,f⟩ := build m le_rfl
  exact block x h f

end CutOverlaps.Dictionary
