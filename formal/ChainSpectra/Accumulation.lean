import ChainSpectra.Cube

/-! Finite-coordinate characterisations of closure and accumulation. -/

open Set Filter Topology
namespace ChainSpectra

theorem derived_near {Y : Type*} [TopologicalSpace Y] {A : Set Y} {y : Y} :
    y ∈ derivedSet A ↔ ∀ U ∈ 𝓝 y, ∃ z ∈ U, z ∈ A ∧ z ≠ y := by
  rw [mem_derivedSet, accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    mem_closure_iff_nhds]
  exact Iff.rfl

variable {I : Type*} {K : Set (Set I)} {s : Set I}

theorem agrees_nhds (s : Set I) {E : Set I} (hE : E.Finite) :
    {t | agrees s t E} ∈ 𝓝 s := cube_nhds.mpr ⟨E,hE,fun _ h => h⟩

theorem derived_cube :
    s ∈ derivedSet K ↔
      ∀ E : Set I, E.Finite → ∃ t ∈ K, t ≠ s ∧ agrees s t E := by
  constructor
  · intro h E hE
    obtain ⟨t,ht,hk,hn⟩ := derived_near.mp h _ (agrees_nhds s hE)
    exact ⟨t,hk,hn,ht⟩
  · intro h
    apply derived_near.mpr
    intro U hU
    obtain ⟨E,hE,he⟩ := cube_nhds.mp hU
    obtain ⟨t,ht,hn,ha⟩ := h E hE
    exact ⟨t,he t ha,ht,hn⟩

def Hereditary (K : Set (Set I)) : Prop :=
  ∀ ⦃s t⦄, s ∈ K → t ⊆ s → t ∈ K

def extensions (K : Set (Set I)) (s : Set I) := {i | i ∉ s ∧ insert i s ∈ K}

theorem finite_derived_iff (hk : Hereditary K) (hs : s.Finite) :
    s ∈ derivedSet K ↔ (extensions K s).Infinite := by
  constructor
  · intro h hfin
    obtain ⟨t,ht,hn,ha⟩ := derived_cube.mp h _ (hs.union hfin)
    have hst : s ⊆ t := fun i hi => (ha i (.inl hi)).mp hi
    obtain ⟨i,hi,his⟩ := Set.not_subset.mp (fun hts => hn (Subset.antisymm hts hst))
    have he : i ∈ extensions K s := ⟨his,hk ht (insert_subset hi hst)⟩
    exact his ((ha i (.inr he)).mpr hi)
  · intro h
    apply derived_cube.mpr
    intro E hE
    obtain ⟨i,⟨hi,he⟩,hne⟩ := h.exists_notMem_finite hE
    refine ⟨insert i s,he,?_,?_⟩
    · intro e
      exact hi (e ▸ mem_insert i s)
    · intro j hj
      rw [mem_insert_iff, or_iff_right (show j ≠ i from fun e => hne (e ▸ hj))]

end ChainSpectra
