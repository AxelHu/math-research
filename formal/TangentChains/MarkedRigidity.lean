import TangentChains.MarkedBody
import Mathlib.Data.Finset.Max

/-! On the nested ball body all n affine inequalities can hold
simultaneously only at the marked point. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

variable {n : ℕ} {y : Vec n}

theorem last_bad {α : Type*} [Fintype α] [LinearOrder α] (P : α → Prop) (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, i < j → ¬P j := by
  let D := Finset.univ.filter P
  have hd : D.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  exact ⟨D.max' hd,(Finset.mem_filter.mp (D.max'_mem hd)).2,fun j hj h' =>
    hj.not_ge (Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))⟩

theorem rigid_rows {z : Fin n → Vec n} (hz : ∀ i, InLayer i (z i))
    (he : ∀ j, y j = center j + ∑ i, z i j) (hf : ∀ i, form i 1 y ≤ 0) :
    ∀ i, z i = row i := by
  by_contra! h
  obtain ⟨i,hi,hh⟩ := last_bad (fun i => z i ≠ row i) h
  have hi' : y i = center i + z i i := by
    rw [he,Finset.sum_eq_single i]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hji|hij
      · exact (hz j).2 i hji
      rw [not_not.mp (hh j hij)]
      exact if_neg hij.ne
    · simp
  apply hi
  apply (unit_pair (row_sq i) (hz i).1).2
  rw [row_pair]
  have hg := hf i
  by_cases h0 : i.val = 0
  · simp only [form,orientation,center,if_pos h0,hi'] at hg ⊢
    linarith only [hg]
  simp only [form,orientation,center,if_neg h0,hi'] at hg ⊢
  linarith only [hg]

theorem marked_unique (hy : y ∈ body n) (hf : ∀ i, form i 1 y ≤ 0) : y = mark := by
  obtain ⟨z,hz,he⟩ := hy
  have hall := rigid_rows hz he hf
  funext j
  rw [he]
  simp [hall,mark,row]

theorem some_positive (hy : y ∈ body n) (hne : y ≠ mark) : ∃ i, 0 < form i 1 y := by
  by_contra! h
  exact hne (marked_unique hy h)

end TangentChains.Marked
