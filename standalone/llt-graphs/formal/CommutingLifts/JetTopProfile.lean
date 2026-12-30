module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cut bounds and recession of the top degree under a single deletion
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetTop

open Finset
open scoped Classical

/-- Widths of the rows of the Young diagram. Zeros are allowed. -/
abbrev Shape (r : ℕ) := Fin r → ℕ

variable {r : ℕ}
def columns (h : Shape r) (m : ℕ) : ℕ := ∑ i, min (h i) m
def top (h : Shape r) : ℕ := ∑ i, i.val * h i
def tall (h : Shape r) (m : ℕ) : ℕ :=
  (univ.filter fun i => m < h i).card
def trim (h : Shape r) (p : Fin r) : Shape r :=
  fun i => if i = p then h i - 1 else h i

lemma columns_zero (h : Shape r) : columns h 0 = 0 := by
  simp [columns]

lemma columns_step (h : Shape r) (m : ℕ) :
    columns h (m+1) = columns h m + tall h m := by
  have e : (∑ i, if m < h i then (1:ℕ) else 0) = tall h m := by
    rw [← sum_filter]
    simp [tall]
  rw [← e]
  unfold columns
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> omega

lemma columns_trivial (h : Shape r) (m : ℕ) :
    columns h m ≤ ∑ i, h i :=
  sum_le_sum fun _ _ => min_le_left _ _

lemma tall_early (h : Shape r) (hh : Antitone h)
    (k : Fin r) (m : ℕ) (hm : h k ≤ m) :
    tall h m ≤ k.val := by
  rw [← Fin.card_Iio]
  apply card_le_card
  intro j hj
  have hs := (mem_filter.mp hj).2
  rw [mem_Iio]
  by_contra! hc
  exact (not_lt_of_ge (le_trans (hh hc) hm)) hs

lemma tall_bound (h : Shape r) (m : ℕ) : tall h m ≤ r := by
  simpa [tall] using card_le_card (filter_subset (fun i => m < h i) univ)

lemma last_equal (h : Shape r) (hh : Antitone h) (k : Fin r) :
    ∃ p, k ≤ p ∧ h k = h p ∧ Antitone (trim h p) := by
  let s := univ.filter fun i => h i = h k
  have hk : k ∈ s := by simp [s]
  let p := s.max' ⟨k, hk⟩
  have hp : p ∈ s := max'_mem s _
  have pe := (mem_filter.mp hp).2
  refine ⟨p, le_max' s k hk, pe.symm, ?_⟩
  intro i j hij
  unfold trim
  by_cases hi : i = p
  · subst i
    by_cases hj : j = p
    · subst j
      exact le_rfl
    have hlt : h j < h p := by
      refine lt_of_le_of_ne (hh hij) ?_
      intro eq
      have hjs : j ∈ s := mem_filter.mpr ⟨mem_univ _, eq.trans pe⟩
      exact hj (le_antisymm (le_max' s j hjs) hij)
    simp [hj]
    omega
  · have hle := hh hij
    simp only [ite_eq_right hi]
    split <;> omega

theorem trim_size (h : Shape r) (p : Fin r) (hp : 0 < h p) :
    (∑ i, trim h p i) + 1 = ∑ i, h i := by
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add univ h (mem_univ p)]
  have e : ∑ i ∈ univ.erase p, trim h p i = ∑ i ∈ univ.erase p, h i := by
    apply sum_congr rfl
    intro i hi
    simp [trim, (mem_erase.mp hi).1]
  rw [e, add_assoc]
  simp [trim, Nat.sub_add_cancel hp]

theorem trim_top (h : Shape r) (p : Fin r) (hp : 0 < h p) :
    top (trim h p) + p.val = top h := by
  unfold top
  rw [← sum_erase_add _ _ (mem_univ p),
      ← sum_erase_add univ (fun i => i.val * h i) (mem_univ p)]
  have e : (∑ i ∈ univ.erase p, i.val * trim h p i) =
      ∑ i ∈ univ.erase p, i.val * h i := by
    apply sum_congr rfl
    intro i hi
    simp [trim, (mem_erase.mp hi).1]
  rw [e, add_assoc]
  congr 1
  simp only [trim, ite_true]
  calc
    _ = p.val * (h p - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [Nat.sub_add_cancel hp]

theorem trim_columns (h : Shape r) (p : Fin r) (hp : 0 < h p) (m : ℕ) :
    columns (trim h p) m + (if h p ≤ m then 1 else 0) = columns h m := by
  unfold columns
  rw [← sum_erase_add _ _ (mem_univ p),
      ← sum_erase_add univ (fun i => min (h i) m) (mem_univ p)]
  have e : (∑ i ∈ univ.erase p, min (trim h p i) m) =
      ∑ i ∈ univ.erase p, min (h i) m := by
    apply sum_congr rfl
    intro i hi
    simp [trim, (mem_erase.mp hi).1]
  rw [e]
  simp only [trim, ite_true]
  split <;> omega

end JetTop

end
end CommutingLifts
