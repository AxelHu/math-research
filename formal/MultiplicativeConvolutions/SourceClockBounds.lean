import MultiplicativeConvolutions.ActualClockRescaling

/-! Uniform source clock bounds are obtained from the finite family of
genuine nonzero strict contraction ratios, even if the arm set is empty. -/
noncomputable section
namespace MultiplicativeConvolutions.SourceClockBounds
open Finset
open MultiplicativeConvolutions.ActualClockRescaling
open scoped Classical
theorem bounds {I : Type*} [Fintype I] {m : I→ℕ} (s : ∀ i,Fin (m i)→ℝ)
    (hs : ∀ i j,0 < abs (s i j) ∧ abs (s i j)<1) :
    ∃ a B : ℝ,0<a ∧ 0<B ∧ (∀ i j,a≤clockDuration (s i) j) ∧ (∀ i j,clockDuration (s i) j≤B) := by
  let D (z : Σ i,Fin (m i)) := clockDuration (s z.1) z.2
  let S := insert (1:ℝ) (Finset.univ.image D)
  have hn : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have hpos (v : ℝ) (hv : v∈S) : 0<v := by
    rcases Finset.mem_insert.mp hv with rfl | h
    · norm_num
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact neg_pos.mpr (Real.log_neg (hs z.1 z.2).1 (hs z.1 z.2).2)
  have hmem (i) (j : Fin (m i)) : clockDuration (s i) j∈S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_univ _,rfl⟩)
  exact ⟨S.min' hn,S.max' hn,hpos _ (S.min'_mem hn),hpos _ (S.max'_mem hn),
    fun i j=>S.min'_le _ (hmem i j),fun i j=>S.le_max' _ (hmem i j)⟩
end MultiplicativeConvolutions.SourceClockBounds
