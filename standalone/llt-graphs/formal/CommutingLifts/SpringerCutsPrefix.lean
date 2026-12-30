module
public import CommutingLifts.SpringerCutsInverse
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The loss of a strictly decreasing list at a permuted prefix
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace SpringerCuts

open Finset
open scoped Classical

namespace Prefix

variable {u : ℕ → ℤ} {w : ℕ → ℕ} {k a b : ℕ}

def cost (u : ℕ → ℤ) (w : ℕ → ℕ) (k : ℕ) : ℤ :=
  (∑ i ∈ range k, u i) - ∑ j ∈ (range k).image w, u j

def moved (w : ℕ → ℕ) (k : ℕ) : Prop := (range k).image w ≠ range k

def missing (w : ℕ → ℕ) (k : ℕ) := range k \ (range k).image w

def extra (w : ℕ → ℕ) (k : ℕ) := (range k).image w \ range k

lemma same (inj : Function.Injective w) :
    #(missing w k) = #(extra w k) :=
  card_sdiff_comm (card_image_of_injective (range k) inj).symm

lemma changes (inj : Function.Injective w) (h : moved w k) :
    (missing w k).Nonempty ∧ (extra w k).Nonempty := by
  have hn : ¬ range k ⊆ (range k).image w := fun he =>
    h (eq_of_subset_of_card_le he (card_image_of_injective _ inj).le).symm
  obtain ⟨i, hi, ni⟩ := not_subset.mp hn
  have hm : (missing w k).Nonempty := ⟨i, mem_sdiff.mpr ⟨hi, ni⟩⟩
  exact ⟨hm, card_pos.mp ((same inj) ▸ card_pos.mpr hm)⟩

lemma diff (u : ℕ → ℤ) (w : ℕ → ℕ) (k : ℕ) :
    cost u w k = (∑ i ∈ missing w k, u i) - ∑ j ∈ extra w k, u j := by
  have sums (s t : Finset ℕ) : (∑ i ∈ s \ t, u i) + ∑ i ∈ s ∩ t, u i = ∑ i ∈ s, u i := by
    rw [← sum_sdiff (f := u) (inter_subset_left (s₁ := s) (s₂ := t))]
    congr 2
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have e := sums (range k) ((range k).image w)
  have f := sums ((range k).image w) (range k)
  rw [inter_comm] at f
  unfold cost missing extra
  omega

theorem cross (hu : StrictAnti u) (inj : Function.Injective w)
    (ha : a ∈ missing w k) (hb : b ∈ extra w k) :
    u a - u b ≤ cost u w k := by
  let A := (missing w k).erase a
  let B := (extra w k).erase b
  have size : #A = #B := by
    have h := same (k := k) inj
    have h₁ := card_erase_add_one ha
    have h₂ := card_erase_add_one hb
    unfold A B
    omega
  have m : #A • u k ≤ ∑ i ∈ A, u i := by
    apply card_nsmul_le_sum
    intro i hi
    exact (hu (mem_range.mp (mem_sdiff.mp (mem_of_mem_erase hi)).1)).le
  have e : (∑ i ∈ B, u i) ≤ #B • u k := by
    apply sum_le_card_nsmul
    intro i hi
    exact hu.antitone (le_of_not_gt (mt mem_range.mpr (mem_sdiff.mp (mem_of_mem_erase hi)).2))
  rw [← size] at e
  rw [diff, ← sum_erase_add _ u ha, ← sum_erase_add _ u hb]
  have := e.trans m
  unfold A B at this
  omega

theorem positive (hu : StrictAnti u) (inj : Function.Injective w)
    (h : moved w k) : 0 < cost u w k := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := changes inj h
  have l := mem_range.mp (mem_sdiff.mp ha).1
  have g := mt mem_range.mpr (mem_sdiff.mp hb).2
  exact lt_of_lt_of_le (sub_pos.mpr (hu (show a < b by omega))) (cross hu inj ha hb)

end Prefix

end SpringerCuts

end
end CommutingLifts
