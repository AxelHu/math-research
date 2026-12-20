import TangentChains.Halfspace

/-! A deletion-minimal cover of a set by a prescribed finite list of
strict positive halfspaces. Each retained index has a private point. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

theorem minimal_cover (C : Set E) (F : ι → E →ₗ[ℝ] ℝ) (s : Finset ι)
    (hc : ∀ x ∈ C, ∃ i ∈ s, 0 < F i x) :
    ∃ t : Finset ι, t ⊆ s ∧ (∀ x ∈ C, ∃ i : t, 0 < F i x) ∧
      ∀ i : t, ∃ x ∈ C, ∀ j : t, j ≠ i → F j x ≤ 0 := by
  let A := s.powerset.filter (fun t => ∀ x ∈ C, ∃ i ∈ t, 0 < F i x)
  have hs : s ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),hc⟩
  obtain ⟨t,ht,hm⟩ := Finset.exists_min_image A Finset.card ⟨s,hs⟩
  obtain ⟨hts,hh⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp hts
  refine ⟨t,hsub,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,h⟩ := hh x hx
    exact ⟨⟨i,hi⟩,h⟩
  intro i
  by_contra! h
  have hu : t.erase i.val ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.Subset.trans (Finset.erase_subset _ _) hsub),?_⟩
    intro x hx
    obtain ⟨j,hj,hj'⟩ := h x hx
    exact ⟨j.val,Finset.mem_erase.mpr ⟨fun he => hj (Subtype.ext he),j.property⟩,hj'⟩
  exact (Finset.card_erase_lt_of_mem i.property).not_ge (hm _ hu)

end TangentChains.Reduction
