import AtomicProfiles.Hamming
import Mathlib.Data.Finset.Powerset

/-! Repeated binary words in radix b, encoded by their occupied places. -/

namespace AtomicProfiles
open Finset

def numeral (b : ℕ) (s : Finset ℕ) := ∑ i ∈ s, b^i

variable {b k n : ℕ} {s t : Finset ℕ}

lemma numeral_full (hb : 2 ≤ b) (n : ℕ) :
    numeral b (range n) * (b-1) + 1 = b^n := by
  have h := geom_sum_mul_add (b-1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
  exact h

lemma numeral_lt (hb : 2 ≤ b) (hs : s ⊆ range n) : numeral b s < b^n := by
  have he := numeral_full hb n
  have hle : numeral b s ≤ numeral b (range n) :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have hm := Nat.le_mul_of_pos_right (numeral b (range n)) (show 0 < b-1 by omega)
  omega

lemma numeral_lt_period (hb : 2 ≤ b) (hs : s ∈ (range n).powersetCard k)
    (hk : k < n) : numeral b s < b^n-1 := by
  obtain ⟨hsub, he⟩ := mem_powersetCard.mp hs
  have hne : ¬ range n ⊆ s := by
    intro h
    have := card_le_card h
    rw [card_range, he] at this
    omega
  have hpos : 0 < numeral b (range n \ s) :=
    sum_pos (fun i _ => by positivity) (sdiff_nonempty.mpr hne)
  have heq : numeral b (range n \ s) + numeral b s = numeral b (range n) :=
    sum_sdiff hsub
  have hlt := numeral_lt hb (Subset.refl (range n))
  omega

lemma numeral_erase (hs : s ⊆ range (n+1)) :
    s.erase n ⊆ range n := by
  intro i hi
  obtain ⟨hne,hmem⟩ := mem_erase.mp hi
  exact mem_range.mpr (by have := mem_range.mp (hs hmem); omega)

lemma numeral_insert (b n : ℕ) (s : Finset ℕ) :
    numeral b s = numeral b (s.erase n) + if n ∈ s then b^n else 0 := by
  by_cases hs : n ∈ s
  · rw [if_pos hs]
    exact (sum_erase_add _ _ hs).symm
  · rw [if_neg hs, add_zero, erase_eq_of_notMem hs]

theorem numeral_injective (hb : 2 ≤ b) (hs : s ⊆ range n) (ht : t ⊆ range n)
    (he : numeral b s = numeral b t) : s = t := by
  induction n generalizing s t with
  | zero =>
    simp only [range_zero, subset_empty] at hs ht
    rw [hs, ht]
  | succ n ih =>
    have hs' := numeral_erase hs
    have ht' := numeral_erase ht
    have h₁ := numeral_lt hb hs'
    have h₂ := numeral_lt hb ht'
    rw [numeral_insert b n s, numeral_insert b n t] at he
    by_cases hsn : n ∈ s <;> by_cases htn : n ∈ t
    · rw [if_pos hsn, if_pos htn] at he
      exact (insert_erase hsn).symm.trans ((congrArg (insert n)
        (ih hs' ht' (by omega))).trans (insert_erase htn))
    · rw [if_pos hsn, if_neg htn] at he
      omega
    · rw [if_neg hsn, if_pos htn] at he
      omega
    · rw [if_neg hsn, if_neg htn] at he
      have h := ih hs' ht' (by omega)
      rwa [erase_eq_of_notMem hsn, erase_eq_of_notMem htn] at h

end AtomicProfiles
