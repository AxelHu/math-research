import ChainSpectra.Local
import ChainSpectra.CompactImage

/-! Commutation with the derived set, even when infinitely many
members of the family have the same image. -/

open Set Filter Topology
namespace ChainSpectra

variable {I Y : Type*} [TopologicalSpace Y]
  {K : Set (Set I)} {s : Set I} {f : Set I → Y}

theorem finite_push (hk : Hereditary K) (hf : ContinuousOn f K)
    (hc : LocalCondition K f) (hs : s ∈ K) (he : s.Finite) (hd : s ∈ derivedSet K) :
    f s ∈ derivedSet (f '' K) := by
  apply derived_near.mpr
  intro U hU
  let T := {t ∈ 𝒫 s | f t = f s}
  let exceptions (t : Set I) := {i | insert i t ∈ K ∧ f (insert i t) ∉ U}
  have ht : T.Finite := he.powerset.subset (fun _ h => h.1)
  have hb : (⋃ t ∈ T, exceptions t).Finite := by
    apply ht.biUnion
    rintro t ⟨hsub,heq⟩
    exact finite_insert_exceptions hf (hk hs hsub) (heq.symm ▸ hU)
  obtain ⟨i,hi,hout,t,hsub,hts,hne⟩ := visible hc hs he ((finite_derived_iff hk he).mp hd) hb
  have hm : insert i t ∈ K := hk hi.2 (insert_subset_insert hsub)
  refine ⟨f (insert i t),?_,⟨_,hm,rfl⟩,hne⟩
  by_contra h
  exact hout (mem_iUnion₂.mpr ⟨t,⟨hsub,hts⟩,hm,h⟩)

theorem push_derived [T1Space Y] (hk : Hereditary K) (hclosed : IsClosed K)
    (hf : ContinuousOn f K) (hc : LocalCondition K f) :
    f '' derivedSet K ⊆ derivedSet (f '' K) := by
  rintro _ ⟨s,hs,rfl⟩
  have hdk := (isClosed_iff_derivedSet_subset _).mp hclosed
  let H := {t ∈ derivedSet K | t.Finite}
  have hs' : s ∈ closure H := finite_dense (hk.derived hclosed) hs
  have hm : H ⊆ K := fun _ h => hdk h.1
  have hp := ((hf s (hdk hs)).mono hm).mem_closure_image hs'
  refine (isClosed_derivedSet _).closure_subset (closure_mono ?_ hp)
  rintro _ ⟨t,⟨ht,hfin⟩,rfl⟩
  exact finite_push hk hf hc (hdk ht) hfin ht

theorem derived_image [T2Space Y] (hk : Hereditary K) (hclosed : IsClosed K)
    (hf : ContinuousOn f K) (hc : LocalCondition K f) :
    derivedSet (f '' K) = f '' derivedSet K :=
  Subset.antisymm (lift_derived hclosed.isCompact hf) (push_derived hk hclosed hf hc)

end ChainSpectra
