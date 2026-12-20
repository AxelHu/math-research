import WeightedSpectrum.FourInsert

/-! Disjoint certified positions give a large set of distinct image
numerators for each type of exceptional letter. -/

namespace WeightedSpectrum.Four
open Finset

variable {r q m i : ℕ}

theorem digit_lt {u v : ℕ} (hq : r ≤ q)
    (hi : i ≤ m) (hu : u < 2^i) (hv : v < 2^(m-i)) (hr : 0 < r) :
    digit r q m i (u,v) < q*2^m := by
  have ht := (Nat.mul_lt_mul_of_pos_left hv hr).trans_le
    (Nat.mul_le_mul_right _ hq)
  calc
    _ < q * 2^(m-i) * (u+1) := by
      simp only [digit, Nat.mul_add, mul_one]
      omega
    _ ≤ q * 2^(m-i) * 2^i := Nat.mul_le_mul_left _ hu
    _ = q * 2^m := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi]

theorem fibre_card (hr : 0 < r) (hq : r ≤ q) :
    (fibre r q m i).card = (safe r q i).card * 2^(m-i) := by
  rw [fibre, card_image_iff.mpr, card_product, card_range]
  rintro ⟨x,i'⟩ hx ⟨y,j'⟩ hy he
  have hp : 0 < q * 2^(m-i) := Nat.mul_pos (hr.trans_le hq) (by positivity)
  have hi := (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_product.mp hx).2) hr).trans_le
    (Nat.mul_le_mul_right _ hq)
  have hj := (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_product.mp hy).2) hr).trans_le
    (Nat.mul_le_mul_right _ hq)
  change q * 2^(m-i) * x + r * i' = q * 2^(m-i) * y + r * j' at he
  have hxy : x = y := by
    dsimp only at hi hj
    rcases lt_trichotomy x y with h|h|h
    · have h' := Nat.mul_le_mul_left (q * 2^(m-i)) h
      rw [Nat.mul_succ] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_left (q * 2^(m-i)) h
      rw [Nat.mul_succ] at h'
      omega
  subst y
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel he))

def choices (r q m : ℕ) : Finset ℕ :=
  (range m).biUnion fun i => fibre r q m (i+1)

theorem choices_lt (hr : 0 < r) (hq : r ≤ q) {z : ℕ}
    (hz : z ∈ choices r q m) : z < q * 2^m := by
  obtain ⟨j, hj, hz⟩ := mem_biUnion.mp hz
  obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_image.mp hz
  exact digit_lt hq (mem_range.mp hj)
    (safe_lt (Nat.succ_pos j) (mem_product.mp huv).1).1
    (mem_range.mp (mem_product.mp huv).2) hr

theorem choices_card (hr : 0 < r) (hq : r ≤ q)
    (hc : r.Coprime q) (ho : r.Coprime 2) (hm : 4*m ≤ q) :
    m * 2^m ≤ 4 * (choices r q m).card := by
  have hd : Set.PairwiseDisjoint (↑(range m) : Set ℕ) (fun i => fibre r q m (i+1)) := by
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact (fibre_disjoint hr hq hc ho (Nat.succ_lt_succ h)
        (mem_range.mp hj) (Nat.succ_pos i)).symm
    · exact fibre_disjoint hr hq hc ho (Nat.succ_lt_succ h)
        (mem_range.mp hi) (Nat.succ_pos j)
  unfold choices
  rw [card_biUnion hd, Finset.mul_sum]
  calc
    _ = ∑ _j ∈ range m, 2^m := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [fibre_card hr hq, ← mul_assoc]
      have h := Nat.mul_le_mul_right (2^(m-(j+1)))
        (safe_card (r:=r) (q:=q) (i:=j+1) (by omega) (by omega))
      rw [← pow_add, Nat.add_sub_of_le (show j+1 ≤ m by omega)] at h
      exact h

end WeightedSpectrum.Four
