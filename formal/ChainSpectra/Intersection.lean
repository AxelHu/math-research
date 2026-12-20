import ChainSpectra.Tower

/-! At limit stages use the nested closed intersections on each fibre. -/

open Set Topology
namespace ChainSpectra

variable {X Y J : Type*} [TopologicalSpace X] [T2Space X]
  [TopologicalSpace Y] [T1Space Y] [LinearOrder J] [Nonempty J]
  {f : X → Y} {A : J → Set X}

theorem image_inter (ha : Antitone A) (hc : ∀ j, IsCompact (A j))
    (hf : ∀ j, ContinuousOn f (A j)) :
    (⋂ j, f '' A j) = f '' (⋂ j, A j) := by
  apply Subset.antisymm
  · intro y hy
    let F (j : J) := A j ∩ f ⁻¹' {y}
    have hF (j) : IsClosed (F j) :=
      (hf j).preimage_isClosed_of_isClosed (hc j).isClosed isClosed_singleton
    have hd : Directed (· ⊇ ·) F := by
      intro i j
      exact ⟨max i j, inter_subset_inter_left _ (ha (le_max_left _ _)),
        inter_subset_inter_left _ (ha (le_max_right _ _))⟩
    have hn (j) : (F j).Nonempty := by
      obtain ⟨x,hx,he⟩ := mem_iInter.mp hy j
      exact ⟨x,hx,he⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hd hn (fun j => (hc j).of_isClosed_subset (hF j) inter_subset_left) hF
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨x,mem_iInter.mpr fun i => (mem_iInter.mp hx i).1,(mem_iInter.mp hx j).2⟩
  · exact fun _ h => mem_iInter.mpr fun j => image_mono (iInter_subset A j) h

end ChainSpectra
