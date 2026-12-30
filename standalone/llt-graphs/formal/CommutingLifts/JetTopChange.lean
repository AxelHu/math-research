module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Polarized column words, weights and uniqueness of a single transfer
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

namespace Tensor
variable {I S : Type*} [Fintype I]

def total (d : S → ℕ) (w : I → S) := ∑ i, d (w i)

/-- One slot is changed from a to b. -/
def Single (w v : I → S) (a b : S) : Prop :=
  ∃ i, w i = a ∧ v i = b ∧ ∀ j, j ≠ i → w j = v j

lemma total_erase (d : S → ℕ) {w v : I → S} {i : I}
    (he : ∀ j, j ≠ i → w j = v j) :
    total d w + d (v i) = total d v + d (w i) := by
  have e : (∑ j ∈ univ.erase i, d (w j)) = ∑ j ∈ univ.erase i, d (v j) := by
    apply sum_congr rfl
    intro j hj
    rw [he j (mem_erase.mp hj).1]
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i),
      ← sum_erase_add univ (fun j => d (v j)) (mem_univ i), e]
  omega

lemma Single.totals {w v : I → S} {a b : S}
    (h : Single w v a b) (d : S → ℕ) : total d w + d b = total d v + d a := by
  obtain ⟨i, rfl, rfl, he⟩ := h
  exact total_erase d he

lemma identify {a b c d : S} (hne : a ≠ b)
    (h : ∀ f : S → ℕ, f a + f d = f c + f b) : a = c ∧ b = d := by
  have ac : a = c := by
    by_contra ne
    have e := h (fun x => if x = a then 1 else 0)
    simp [Ne.symm hne, Ne.symm ne] at e
  subst c
  have e := h (fun x => if x = b then 1 else 0)
  simp at e
  exact ⟨rfl, e.symm⟩

lemma one_drop {w v : I → S} (d : S → ℕ)
    (less : ∀ i, w i = v i ∨ d (v i) < d (w i))
    (e : total d w = total d v + 1) :
    ∃ i, w i ≠ v i ∧ ∀ j, j ≠ i → w j = v j := by
  have hg (i : I) : d (v i) ≤ d (w i) := by
    rcases less i with eq | lt
    · rw [eq]
    · exact lt.le
  have ex : ∃ i, w i ≠ v i := by
    by_contra! h
    rw [funext h] at e
    omega
  obtain ⟨i, hi⟩ := ex
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra ne
  have li := (less i).resolve_left hi
  have lj := (less j).resolve_left ne
  let s := (univ.erase i).erase j
  have le : (∑ l ∈ s, d (v l)) ≤ ∑ l ∈ s, d (w l) :=
    sum_le_sum fun l _ => hg l
  have ix (a : I → S) : total d a =
      (∑ l ∈ s, d (a l)) + d (a j) + d (a i) := by
    unfold total s
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hj, mem_univ j⟩), sum_erase_add _ _ (mem_univ i)]
  rw [ix w, ix v] at e
  omega

end Tensor

end JetTop

end
end CommutingLifts
