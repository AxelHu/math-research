import CutOverlaps.GrowthReal

/-! A vanishing sum with a nonzero term has two comparable
terms of distinct indices. We only need the number of
summands as comparison factor. -/

noncomputable section
open Finset
namespace CutOverlaps.Barrier

variable {i : ℕ} {s : Finset ℕ} {f : ℕ → ℂ}

theorem competitor (hi : i ∈ s) (live : 0 < ‖f i‖) (zero : ∑ j ∈ s, f j = 0) :
    ∃ j ∈ s, j ≠ i ∧ ‖f i‖ ≤ (s.card:ℝ)*‖f j‖ := by
  have cancel : ∑ j ∈ s.erase i, f j = - f i :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add s f hi).trans zero)
  have rest : (s.erase i).Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,sum_empty,eq_comm,neg_eq_zero] at cancel
    exact (norm_pos_iff.mp live) cancel
  obtain ⟨j,hj,big⟩ := exists_max_image (s.erase i) (fun k => ‖f k‖) rest
  refine ⟨j,(mem_erase.mp hj).2,(mem_erase.mp hj).1,?_⟩
  calc
    _ = ‖∑ j ∈ s.erase i, f j‖ := by rw [cancel,norm_neg]
    _ ≤ ∑ k ∈ s.erase i, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ s.erase i, ‖f j‖ := sum_le_sum big
    _ = ((s.erase i).card:ℝ)*‖f j‖ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (norm_nonneg _)

theorem alternatives (live : ∃ k ∈ s, 0 < ‖f k‖) (zero : ∑ j ∈ s, f j = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ 0 < ‖f j‖ ∧
      ‖f i‖ ≤ (s.card:ℝ)*‖f j‖ ∧ ‖f j‖ ≤ (s.card:ℝ)*‖f i‖ := by
  obtain ⟨k,hk,nz⟩ := live
  obtain ⟨i,hi,big⟩ := exists_max_image s (fun m => ‖f m‖) ⟨k,hk⟩
  have pos : 0 < ‖f i‖ := nz.trans_le (big _ hk)
  obtain ⟨j,hj,ne,le⟩ := competitor hi pos zero
  have pj : 0 < ‖f j‖ := pos_of_mul_pos_right (pos.trans_le le) (Nat.cast_nonneg _)
  have high : (1:ℝ) ≤ s.card := by exact_mod_cast (show 1 ≤ s.card from card_pos.mpr ⟨_,hi⟩)
  have low := (show ‖f j‖ ≤ ‖f i‖ from big _ hj).trans (le_mul_of_one_le_left pos.le high)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨j,hj,i,hi,h,pos,low,le⟩
  exact ⟨i,hi,j,hj,h,pj,le,low⟩

end CutOverlaps.Barrier
