import ChainSpectra.Accumulation

/-! A hereditary family remains hereditary after taking limit points. -/

open Set Topology
namespace ChainSpectra

variable {I : Type*} {K : Set (Set I)} {s t : Set I}

theorem infinite_derived (hk : Hereditary K) (hs : s.Infinite) (hm : s ∈ K) :
    s ∈ derivedSet K := by
  apply derived_cube.mpr
  intro E hE
  refine ⟨s ∩ E, hk hm inter_subset_left,?_,?_⟩
  · intro h
    have h' : (s ∩ E).Finite := hE.subset inter_subset_right
    exact hs (h ▸ h')
  · intro i hi
    exact ⟨fun h => ⟨h,hi⟩,fun h => h.1⟩

theorem Hereditary.derived (hk : Hereditary K) (hc : IsClosed K) :
    Hereditary (derivedSet K) := by
  intro s t hs hts
  have hm := (isClosed_iff_derivedSet_subset _).mp hc hs
  rcases t.finite_or_infinite with ht|ht
  · apply (finite_derived_iff hk ht).mpr
    rcases s.finite_or_infinite with h|h
    · refine ((finite_derived_iff hk h).mp hs).mono ?_
      rintro i ⟨hi,hk'⟩
      exact ⟨fun hit => hi (hts hit),hk hk' (insert_subset_insert hts)⟩
    · refine (h.diff ht).mono ?_
      rintro i ⟨hi,hout⟩
      exact ⟨hout,hk hm (insert_subset hi hts)⟩
  · exact infinite_derived hk ht (hk hm hts)

theorem finite_dense (hk : Hereditary K) (hm : s ∈ K) :
    s ∈ closure {t ∈ K | t.Finite} := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨E,hE,he⟩ := cube_nhds.mp hU
  refine ⟨s ∩ E, he _ ?_, hk hm inter_subset_left, hE.subset inter_subset_right⟩
  exact fun _ h => ⟨fun hi => ⟨hi,h⟩,fun hi => hi.1⟩

end ChainSpectra
