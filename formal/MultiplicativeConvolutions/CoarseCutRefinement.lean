import MultiplicativeConvolutions.StoppedCylinders

/-! At the next coarse stop, a late cylinder determines the early stop
and any prescribed number of following letters. Thus exclusions
depending on a bounded tail prefix are unions of actual late cells. -/
noncomputable section
namespace MultiplicativeConvolutions.CoarseCutRefinement
open Set MeasureTheory Finset
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.FirstClockCut

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem late_prefix_refines_early_and_tail
    (dur : Fin m→ℝ) {a b : ℝ} (ha : 0<a) (hA : ∀ j,a≤dur j)
    (hb : 0<b) (hB : ∀ j,dur j≤b) {t T : ℝ} (ht : 0≤t) {L : ℕ}
    (hT : t+b+(L:ℝ)*b≤T) {x y : ℕ→Fin m}
    (hAgree : ∀ i<firstCut dur ha hA x T,x i=y i) :
    firstCut dur ha hA y t=firstCut dur ha hA x t ∧
      ∀ i<firstCut dur ha hA x t+L,x i=y i := by
  have H := fresh_letters_by_next_cut dur ha hA hb hB x ht L hT
  have hEarly : firstCut dur ha hA x t<firstCut dur ha hA x T :=
    (Nat.le_add_right _ _).trans_lt H
  exact ⟨firstCut_prefix_invariant dur ha hA t (fun i hi=>hAgree i (hi.trans hEarly)),fun i hi=>hAgree i (hi.trans H)⟩

theorem late_cell_constant_of_local (dur : Fin m→ℝ) {a b : ℝ} (ha : 0<a) (hA : ∀ j,a≤dur j)
    (hb : 0<b) (hB : ∀ j,dur j≤b) {t T : ℝ} (ht : 0≤t) {L K : ℕ}
    (hT : t+b+(L:ℝ)*b≤T) {A : Set (ℕ→Fin m)}
    (hLocal : ∀ x y,firstCut dur ha hA x t=firstCut dur ha hA y t →
      (∀ i<firstCut dur ha hA x t+L,x i=y i) → (x∈A ↔ y∈A))
    {w : Key m K} (hw : w∈goodKeys dur ha hA T K)
    {x y : ℕ→Fin m} (hx : x∈cell w.2) (hy : y∈cell w.2) :
    x∈A ↔ y∈A := by
  have H := cell_cut_eq dur ha hA hw hx
  have hAgree : ∀ i<firstCut dur ha hA x T,x i=y i := by
    rw [H]
    intro i hi
    exact ((mem_cell_iff w.2 x).mp hx ⟨i,hi⟩).trans ((mem_cell_iff w.2 y).mp hy ⟨i,hi⟩).symm
  obtain ⟨he,hp⟩ := late_prefix_refines_early_and_tail dur ha hA hb hB ht hT hAgree
  exact hLocal x y he.symm hp

theorem events_local_at_early_cut_are_late_unions
    (dur : Fin m→ℝ) {a b : ℝ} (ha : 0<a) (hA : ∀ j,a≤dur j)
    (hb : 0<b) (hB : ∀ j,dur j≤b) {t T : ℝ} (ht : 0≤t) {L K : ℕ}
    (hT : t+b+(L:ℝ)*b≤T) (hK : T≤(K:ℝ)*a) {A : Set (ℕ→Fin m)}
    (hLocal : ∀ x y,firstCut dur ha hA x t=firstCut dur ha hA y t →
      (∀ i<firstCut dur ha hA x t+L,x i=y i) → (x∈A ↔ y∈A)) :
    ∃ keys ⊆ goodKeys dur ha hA T K,A=⋃ w∈keys,cell w.2 := by
  classical
  let keys := (goodKeys dur ha hA T K).filter fun w=>(A∩cell w.2).Nonempty
  refine ⟨keys,Finset.filter_subset _ _,Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have H : x∈⋃ w∈goodKeys dur ha hA T K,cell w.2 := by
      rw [(stopped_partition dur ha hA hK).1]
      trivial
    obtain ⟨w,hw'⟩ := mem_iUnion.mp H
    obtain ⟨hw,hxw⟩ := mem_iUnion.mp hw'
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hw,⟨x,hx,hxw⟩⟩,hxw⟩⟩
  · intro y hy
    obtain ⟨w,hw'⟩ := mem_iUnion.mp hy
    obtain ⟨hwk,hyw⟩ := mem_iUnion.mp hw'
    obtain ⟨hw,⟨x,hx,hxw⟩⟩ := Finset.mem_filter.mp hwk
    exact (late_cell_constant_of_local dur ha hA hb hB ht hT hLocal hw hxw hyw).mp hx


end MultiplicativeConvolutions.CoarseCutRefinement
