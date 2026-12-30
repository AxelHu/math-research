module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sum

/-!
# Distances and monotone arrows on an integral Pieri box slice
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Pieri
variable {I : Type*} [Fintype I]

def bounded (s x : I → ℕ) := ∀ i, x i ≤ s i
def size (x : I → ℕ) := ∑ i, x i
def dist (a x : I → ℕ) := ∑ i, (x i - a i)

/-- A transfer from donor i to receiver j. -/
structure Step (x y : I → ℕ) (i j : I) : Prop where
  ne : i ≠ j
  lose : y i + 1 = x i
  gain : y j = x j + 1
  rest : ∀ k, k ≠ i → k ≠ j → y k = x k

variable {a x y s : I → ℕ} {i j : I}

lemma Step.cancel (h : Step x y i j) (f : I → ℕ → ℕ) :
    (∑ k, f k (y k)) + f i (x i) + f j (x j) =
    (∑ k, f k (x k)) + f i (y i) + f j (y j) := by
  let t := (univ.erase i).erase j
  have e (u : I → ℕ) : (∑ k, f k (u k)) =
      (∑ k ∈ t, f k (u k)) + f j (u j) + f i (u i) := by
    unfold t
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨h.ne.symm, mem_univ j⟩)]
    exact (sum_erase_add _ _ (mem_univ i)).symm
  have same : (∑ k ∈ t, f k (y k)) = ∑ k ∈ t, f k (x k) := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨nj,hm⟩ := mem_erase.mp hk
    rw [h.rest k (mem_erase.mp hm).1 nj]
  rw [e x, e y, same]
  omega

theorem Step.preserves (h : Step x y i j) : size y = size x := by
  have e := h.cancel (fun _ k => k)
  have := h.gain
  have := h.lose
  unfold size
  omega

theorem Step.length (h : Step x y i j) (a : I → ℕ) : dist a y ≤ dist a x + 1 := by
  have e := h.cancel (fun k v => v - a k)
  have := h.gain
  have := h.lose
  unfold dist
  omega

theorem Step.rising (h : Step x y i j) (a : I → ℕ) :
    dist a y = dist a x + 1 ↔ x i ≤ a i ∧ a j ≤ x j := by
  have e := h.cancel (fun k v => v - a k)
  have := h.gain
  have := h.lose
  unfold dist
  omega

lemma positive (hne : x ≠ a) (eq : size x = size a) : ∃ i, a i < x i := by
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ a i := by
    by_contra! he
    exact hne (funext he)
  have lt : size x < size a :=
    sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, lt_of_le_of_ne (h i) hi⟩
  exact lt.ne eq

lemma retreat (ba : bounded s a) (bx : bounded s x) (hne : x ≠ a)
    (eq : size x = size a) :
    ∃ y i j, Step y x i j ∧ bounded s y ∧ dist a x = dist a y + 1 := by
  obtain ⟨i,hi⟩ := positive (Ne.symm hne) eq.symm
  obtain ⟨j,hj⟩ := positive hne eq
  have ne : i ≠ j := by rintro rfl; omega
  let y := fun k => if k = i then x i + 1 else if k = j then x j - 1 else x k
  have left : y i = x i + 1 := by simp [y]
  have right : y j = x j - 1 := by simp [y, ne.symm]
  have step : Step y x i j := by
    refine ⟨ne, left.symm, by omega, ?_⟩
    intro k ni nj
    simp [y, ni, nj]
  refine ⟨y,i,j,step,?_,(step.rising a).mpr ⟨by omega,by omega⟩⟩
  intro k
  by_cases e : k = i
  · subst k
    exact left.le.trans (le_trans hi (ba i))
  by_cases f : k = j
  · subst k
    rw [right]
    exact (Nat.sub_le _ _).trans (bx j)
  rw [← step.rest _ e f]
  exact bx k
end Pieri

end JetNext

end
end CommutingLifts
