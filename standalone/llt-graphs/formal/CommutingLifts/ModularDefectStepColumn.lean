module
public import CommutingLifts.ModularDefectSchur
public import CommutingLifts.ModularDefectPath

/-!
# Schur positivity of every local step with a weighted tail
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


variable {d : ℕ → ℕ} {J t : ℕ} {a b j : Fin n}

theorem column_add (he : j.val = J) (hi : b.val + (t+1) = J) :
    (partialColumn n d J t).addEdge b j = partialColumn n d J (t+1) := by
  funext i l
  by_cases e : l = j
  · subst l
    unfold addEdge partialColumn
    simp only [he,le_refl,and_true,ite_true]
    split_ifs <;> first | rfl | omega
  · have en : l.val ≠ J := by omega
    simp [addEdge,partialColumn,en,e]

variable (hd : Shape n d) (ht : t+2 ≤ d J) (he : j.val = J)
    (hb : b.val + (t+1) = J) (ha : a.val + (t+2) = J)

include hd ht he hb ha in
def stepColumn : Trial ℚ (partialColumn n d J t) a b j where
  tri := by
    have hs := hd.slope b.val J (by omega) (by omega)
    refine ⟨by omega,by omega,?_,?_,?_⟩
    all_goals
      unfold partialColumn
      try simp only [he]
      split_ifs <;> first | rfl | omega
  first := realize_column ℚ hd (by omega)
  mid := by
    rw [middle,column_add he hb]
    exact realize_column ℚ hd (by omega)
  last := by
    rw [endBoard,middle,column_add he hb,column_add he ha]
    exact realize_column ℚ hd ht

open Polynomial

include hd ht in
theorem step_positive (hj : J < n) {lam : Fin m → ℕ} (hp : Antitone lam) :
    Alternant.Positive 2
      ((1+X) * (partialColumn n d J (t+1)).schur lam -
       X * (partialColumn n d J t).schur lam - (partialColumn n d J (t+2)).schur lam) := by
  have : d J ≤ J := hd.bound J hj
  let j : Fin n := ⟨J,hj⟩
  let a : Fin n := ⟨J-(t+2),by omega⟩
  let b : Fin n := ⟨J-(t+1),by omega⟩
  have hb : b.val + (t+1) = J := by simp only [b]; omega
  have ha : a.val + (t+2) = J := by simp only [a]; omega
  have he : j.val = J := rfl
  have h := (stepColumn hd ht he hb ha).positive hp
  rw [endBoard,middle,column_add he hb,column_add he ha] at h
  exact h

end Board

end ModularDefect

end
end CommutingLifts
