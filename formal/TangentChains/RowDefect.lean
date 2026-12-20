import TangentChains.LiftRows

/-! A zero last auxiliary coordinate realizes every direction except
the mark. The mark has a unique lift and its defect is zero. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ} {k : Fin n} {b : Rows n}

theorem position_mem (h : b ∈ rows k) : position b ∈ body n :=
  ⟨b.1,h.1,fun _ => rfl⟩

theorem marked_defect (h : b ∈ rows k) (hm : position b = mark) : defect b = 0 := by
  have hf (i : Fin n) : form i 1 (position b) ≤ 0 := by
    rw [hm,form,mark,center,orientation]
    split <;> norm_num
  have he := rigid_rows (y := position b) h.1 (fun _ => rfl) hf
  have hk := h.2
  rw [he,row_sq] at hk
  have hu : b.2 = 0 := by nlinarith only [hk]
  have hz (i : Fin n) : orientation i * b.1 i i = 1 := by
    rw [he,row,if_pos rfl,← pow_two,orientation_sq]
  simp only [defect,hu,hz,sub_self,Finset.sum_const_zero,add_zero]

theorem defect_nonneg {z : Fin n → Vec n} (h : ∀ i, InLayer i (z i))
    (i : Fin n) : 0 ≤ 1 - orientation i * z i i := by
  have hx := (unit_pair (row_sq i) (h i).1).1
  rw [row_pair] at hx
  exact sub_nonneg.mpr hx

theorem positive_rows (k : Fin n) {y : Vec n} (hy : y ∈ body n) (hne : y ≠ mark) :
    ∃ b ∈ rows k, position b = y ∧ 0 < defect b := by
  obtain ⟨z,hz,he⟩ := hy
  have hmem : (z,0) ∈ rows k := ⟨hz,by simpa using (hz k).1⟩
  refine ⟨(z,0),hmem,(funext he).symm,?_⟩
  change 0 < (0:ℝ) + ∑ i, (1 - orientation i * z i i)
  rw [zero_add]
  refine lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => defect_nonneg hz i)) ?_
  intro h0
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => defect_nonneg hz i)).mp h0.symm
  have hall (i : Fin n) : z i = row i := by
    apply (unit_pair (row_sq i) (hz i).1).2
    rw [row_pair]
    exact (sub_eq_zero.mp (hz' i (Finset.mem_univ _))).le
  apply hne
  funext j
  rw [he]
  simp [hall,mark,row]

theorem marked_rows (k : Fin n) : (row,0) ∈ rows k := by
  refine ⟨fun i => ⟨(row_sq i).le,fun _ hj => if_neg hj.ne'⟩,?_⟩
  simp [row_sq]

theorem position_marked : position ((row,0) : Rows n) = mark := by
  ext j
  simp [position,row,mark]

end TangentChains.Marked
