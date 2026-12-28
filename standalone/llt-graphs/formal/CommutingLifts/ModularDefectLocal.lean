module
public import CommutingLifts.ModularDefectSchur

/-!
# The weakened modular triple for ordinary unit interval graphs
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


def edges (h : Fin n → ℕ) : Board (Fin n) :=
  fun i j => if i < j ∧ j.val ≤ h i then 1 else 0

variable {h : Fin n → ℕ}

def ordinary (K : Type*) [Field K] (hm : Monotone h) : (edges h).Realization K where
  E i j := i < j ∧ j.val ≤ h i
  good := by
    refine ⟨fun he => he.1, ?_⟩
    intro i j k hij hjk he _
    exact ⟨⟨hij,le_trans hjk.le he.2⟩,hjk,le_trans he.2 (hm hij.le)⟩
  value i := -MvPolynomial.X i
  used := by
    intro i j he
    rw [edges, ite_eq_left he, pow_one, root]
    abel
  zero i j _ e := ite_eq_right e

def remove (h : Fin n → ℕ) (a b : Fin n) (i : Fin n) := if i = b then h a else h i

variable {a b j : Fin n}
    (hm : Monotone h) (hab : a.val + 1 = b.val) (hbj : b < j)
    (ha : h a + 1 = j.val) (hb : h b = j.val)

include hm hab in
theorem remove_mono : Monotone (remove h a b) := by
  intro i l hil
  unfold remove
  split_ifs <;> exact hm (by omega)

include hm hab in
theorem extend_mono : Monotone (remove h b a) := by
  intro i l hil
  unfold remove
  split_ifs <;> exact hm (by omega)

include hbj ha hb in
theorem removal : (edges (remove h a b)).middle b j = edges h := by
  funext i l
  by_cases e : i = b
  · subst i
    simp only [middle,addEdge,edges,remove,ite_true,true_and]
    split_ifs <;> first | rfl | omega
  · simp [middle,addEdge,edges,remove,e]

include hab hbj ha hb in
theorem extension : (edges h).addEdge a j = edges (remove h b a) := by
  funext i l
  by_cases e : i = a
  · subst i
    simp only [addEdge,edges,remove,ite_true,true_and]
    split_ifs <;> first | rfl | omega
  · simp [addEdge,edges,remove,e]

include hm hab hbj ha hb in
def localTrial : Trial ℚ (edges (remove h a b)) a b j where
  tri := by
    have e : a ≠ b := by omega
    refine ⟨by omega,hbj,?_,?_,?_⟩ <;>
      unfold edges remove <;> split_ifs <;> first | rfl | omega
  first := ordinary ℚ (remove_mono hm hab)
  mid := by
    rw [removal hbj ha hb]
    exact ordinary ℚ hm
  last := by
    rw [endBoard,removal hbj ha hb,extension hab hbj ha hb]
    exact ordinary ℚ (extend_mono hm hab)

open Polynomial

include hm hab hbj ha hb in
/-- No hypothesis on the earlier neighbors of the two consecutive vertices. -/
theorem local_positive {lam : Fin m → ℕ} (hp : Antitone lam) :
    Alternant.Positive 2
      ((1+X) * (edges h).schur lam - X * (edges (remove h a b)).schur lam -
        (edges (remove h b a)).schur lam) := by
  have e := (localTrial hm hab hbj ha hb).positive hp
  rw [endBoard,removal hbj ha hb,extension hab hbj ha hb] at e
  exact e

end Board

end ModularDefect

end
end CommutingLifts
