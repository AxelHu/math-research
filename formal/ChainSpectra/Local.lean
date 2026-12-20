import ChainSpectra.Hereditary

/-! A test involving just the finite subsets of a single face. -/

open Set Filter Topology
namespace ChainSpectra

variable {I Y : Type*} {K H : Set (Set I)} {s : Set I} {f : Set I → Y}

def invisible (K : Set (Set I)) (f : Set I → Y) (s : Set I) :=
  {i ∈ extensions K s | ∀ t ⊆ s, f t = f s → f (insert i t) = f s}

def LocalCondition (K : Set (Set I)) (f : Set I → Y) : Prop :=
  ∀ s ∈ K, s.Finite → (invisible K f s).Finite

theorem LocalCondition.mono (h : LocalCondition K f) (hs : H ⊆ K) :
    LocalCondition H f := by
  intro t ht hfin
  refine (h t (hs ht) hfin).subset ?_
  rintro i ⟨⟨hi,hx⟩,he⟩
  exact ⟨⟨hi,hs hx⟩,he⟩

theorem change_implies_local
    (h : ∀ s ∈ K, s.Finite → ∀ i ∈ extensions K s, f (insert i s) ≠ f s) :
    LocalCondition K f := by
  intro s hs he
  refine finite_empty.subset ?_
  rintro i ⟨hi,hall⟩
  exact (h s hs he i hi (hall s Subset.rfl rfl)).elim

theorem finite_insert_exceptions [TopologicalSpace Y] (hf : ContinuousOn f K) (hs : s ∈ K)
    {U : Set Y} (hU : U ∈ 𝓝 (f s)) :
    {i | insert i s ∈ K ∧ f (insert i s) ∉ U}.Finite := by
  obtain ⟨V,hV,hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hf s hs).preimage_mem_nhdsWithin hU)
  obtain ⟨E,hE,he⟩ := cube_nhds.mp hV
  refine hE.subset ?_
  rintro i ⟨hi,hout⟩
  by_contra h
  refine hout (hVU ⟨he (insert i s) ?_,hi⟩)
  intro j hj
  rw [mem_insert_iff, or_iff_right (show j ≠ i from fun e => h (e ▸ hj))]

theorem visible (hc : LocalCondition K f) (hs : s ∈ K) (he : s.Finite)
    (hi : (extensions K s).Infinite) {E : Set I} (hE : E.Finite) :
    ∃ i ∈ extensions K s, i ∉ E ∧
      ∃ t ⊆ s, f t = f s ∧ f (insert i t) ≠ f s := by
  obtain ⟨i,hu,hout⟩ := hi.exists_notMem_finite (hE.union (hc s hs he))
  refine ⟨i,hu,fun h => hout (.inl h),?_⟩
  by_contra! h
  exact hout (.inr ⟨hu,h⟩)

end ChainSpectra
