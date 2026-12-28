module
public import CommutingLifts.CollisionsRowFolding

/-!
# Frequency distribution and binary semistandard rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Equiv Finset Polynomial
open scoped Classical

namespace Rows

variable {a b j u v m n : ℕ} {x y : ℤ}


theorem distribution (h : x ≤ y) (hj : j ≤ min a b) :
    (∑ u : Fin (j+1), (X : ℤ[X]) ^ score x y a b u.val (j-u.val)) =
      ∑ i ∈ range (j+1), X ^ min (overlap x y a b) i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (X : ℤ[X]) ^ min (overlap x y a b) i)]
  refine Fintype.sum_equiv (permutation (x+a-y-b+j) j) _ _ fun u => ?_
  exact congrArg (fun k => X ^ k) (score_fold h hj (show u.val ≤ j by omega))

theorem frequency (x y : ℤ) (hj : j ≤ min a b) :
    (∑ u : Fin (j+1), (X : ℤ[X]) ^ score x y a b u.val (j-u.val)) =
      ∑ i ∈ range (j+1), X ^ min (contact x y a b) i := by
  rw [contact]
  split
  · exact distribution (by assumption) hj
  rw [← distribution (show y ≤ x - 1 by omega) (show j ≤ min b a by rwa [min_comm])]
  apply Fintype.sum_equiv Fin.revPerm
  intro u
  have he : (Fin.revPerm u).val = j-u.val := by simp [Fin.revPerm_apply,Fin.val_rev]
  rw [swap_score,he,Nat.sub_sub_self (show u.val ≤ j by omega)]

/-- The binary row of length a with u copies of the second letter. -/
def binary (a u : ℕ) (i : Fin a) : Fin 2 := if a-u ≤ i.val then 1 else 0

theorem monotone (a u : ℕ) : Monotone (binary a u) := by
  intro i k h
  unfold binary
  split_ifs <;> omega

theorem count (w : Fin a → Fin 2) : freq w 1 = #{i | w i = 1} := by
  rw [freq,card_filter]
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem binary_freq (hu : u ≤ a) : freq (binary a u) 1 = u := by
  by_cases hu0 : u = 0
  · subst u
    simp [freq,binary]
  let p : Fin a := ⟨a-u,by omega⟩
  have he : univ.filter (fun i => binary a u i = 1) = Ici p := by
    ext i
    simp [binary,p,Fin.le_def]
  rw [count,he,Fin.card_Ici]
  exact Nat.sub_sub_self hu

theorem of_monotone {w : Fin a → Fin 2} (h : Monotone w) :
    w = binary a (freq w 1) := by
  by_cases he : ∃ i, w i = 1
  · let s := univ.filter (fun i => w i = 1)
    have hs : s.Nonempty := he.elim fun i hi => ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    let p := s.min' hs
    have hp : w p = 1 := (mem_filter.mp (min'_mem s hs)).2
    have hf (i : Fin a) : w i = 1 ↔ p ≤ i := by
      constructor
      · exact fun hi => min'_le s _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      intro hpi
      have := h hpi
      omega
    have hh : freq w 1 = a-p.val := by
      rw [count,← Fin.card_Ici]
      exact congrArg Finset.card (by ext i; simp [hf])
    funext i
    rw [binary,hh,Nat.sub_sub_self p.isLt.le]
    have := hf i
    split <;> omega
  push Not at he
  have hz : freq w 1 = 0 := by simp [freq,he]
  funext i
  rw [binary,hz,ite_eq_right (by omega)]
  have := he i
  omega

end Rows

end Collisions

end
end CommutingLifts
