import ChainSpectra.Hereditary
import Mathlib.Order.Zorn

/-! Maximal elements of a closed family exist by compactness.
In a perfect family each maximal element is infinite. -/

open Set Topology
namespace ChainSpectra

variable {I : Type*} {s : Set I} {K : Set (Set I)}

theorem supersets_closed (s : Set I) : IsClosed {t | s ⊆ t} := by
  apply (isClosed_iff_derivedSet_subset _).mpr
  intro t ht i hi
  obtain ⟨u,hu,_,ha⟩ := derived_cube.mp ht _ (finite_singleton i)
  exact (ha i rfl).mpr (hu hi)

theorem maximal_extension (hc : IsClosed K) (hs : s ∈ K) :
    ∃ t, s ⊆ t ∧ Maximal (fun x => x ∈ K) t := by
  refine zorn_subset_nonempty K ?_ s hs
  intro c hsub hchain hn
  letI := hn.to_subtype
  let F (x : c) := K ∩ {t | x.val ⊆ t}
  have hF (x) : IsClosed (F x) := hc.inter (supersets_closed _)
  have hne (x) : (F x).Nonempty := ⟨x.val,hsub x.property,Subset.rfl⟩
  have hd : Directed (· ⊇ ·) F := by
    intro x y
    rcases hchain.total x.property y.property with h|h
    · exact ⟨y,fun _ ht => ⟨ht.1,h.trans ht.2⟩,Subset.rfl⟩
    · exact ⟨x,Subset.rfl,fun _ ht => ⟨ht.1,h.trans ht.2⟩⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd hne (fun x => (hF x).isCompact) hF
  exact ⟨t,(mem_iInter.mp ht (Classical.choice hn.to_subtype)).1,fun x hx => (mem_iInter.mp ht ⟨x,hx⟩).2⟩

theorem perfect_extension (hp : Perfect K) (hs : s ∈ K) :
    ∃ t ∈ K, s ⊆ t ∧ t.Infinite := by
  obtain ⟨t,hst,ht⟩ := maximal_extension hp.closed hs
  refine ⟨t,ht.1,hst,?_⟩
  intro hfin
  have hd := (perfect_iff_eq_derivedSet.mp hp).subset ht.1
  obtain ⟨u,hu,hne,ha⟩ := derived_cube.mp hd t hfin
  have ht' : t ⊆ u := fun i h => (ha i h).mp h
  exact hne (Subset.antisymm (ht.2 hu ht') ht')

end ChainSpectra
