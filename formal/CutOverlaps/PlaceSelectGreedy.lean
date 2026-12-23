import CutOverlaps.PlaceSelectBasic

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

variable {ι : Type}

theorem greedy (R : ι → ι → Prop) (w : ι → ℝ) (B : ℕ)
    (U : Finset ι) (p : ∀ i ∈ U, 0 ≤ w i)
    (self : ∀ i ∈ U, R i i) (sym : ∀ i j, R i j → R j i)
    (deg : ∀ i ∈ U, (U.filter (R i)).card ≤ B) :
    ∃ E ⊆ U, (∑ i ∈ U, w i) ≤ (B:ℝ) * (∑ i ∈ E, w i) ∧
      ∀ i ∈ E, ∀ j ∈ E, R i j → i = j := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hu
    · exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
    obtain ⟨i,hi,mx⟩ := U.exists_max_image w hu
    let N := U.filter (R i)
    let V := U \ N
    have nv : N ⊆ U := Finset.filter_subset _ _
    have vu : V ⊆ U := Finset.sdiff_subset
    have removed : i ∉ V := fun h =>
      (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨hi,self i hi⟩)
    have sub : V ⊂ U := ⟨vu,fun h => removed (h hi)⟩
    have cost : (∑ j ∈ N, w j) ≤ (B:ℝ)*w i := by
      calc
        _ ≤ ∑ _j ∈ N, w i := Finset.sum_le_sum fun j hj => mx j (nv hj)
        _ = (N.card:ℝ)*w i := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (deg i hi)) (p i hi)
    obtain ⟨E,e,hk,free⟩ := ih V sub (fun j hj => p j (vu hj)) (fun j hj => self j (vu hj))
      (fun j hj => (Finset.card_le_card (Finset.monotone_filter_left (R j) vu)).trans
        (deg j (vu hj)))
    refine ⟨insert i E, Finset.insert_subset hi (e.trans vu), ?_, ?_⟩
    · rw [Finset.sum_insert (fun a => removed (e a)),mul_add,add_comm ((B:ℝ)*_),
        ← Finset.sum_sdiff nv]
      exact add_le_add hk cost
    have avoid (j) (hj : j ∈ E) : ¬ R i j := fun y =>
      (Finset.mem_sdiff.mp (e hj)).2 (Finset.mem_filter.mpr ⟨vu (e hj),y⟩)
    intro x hx y hy h
    rcases Finset.mem_insert.mp hx with rfl|cx <;> rcases Finset.mem_insert.mp hy with rfl|cy
    · rfl
    · exact (avoid _ cy h).elim
    · exact (avoid _ cx (sym _ _ h)).elim
    exact free x cx y cy h

end CutOverlaps.PlaceSelect
