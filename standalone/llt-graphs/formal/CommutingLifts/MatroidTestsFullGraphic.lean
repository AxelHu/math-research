module
public import CommutingLifts.MatroidTestsComponentRank

/-!
# Forests of unordered pairs form the complete graphic matroid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions HRank

namespace Complete

variable {s : ℕ} {I J : Set (Edge s)} {e : Edge s}

theorem empty : size (partition (∅ : Set (Edge s))) = 0 := by
  rw [← edges_bot,partition_edges,zero_size]

theorem added (hI : I ⊆ edges ⊤) (hJ : J ⊆ edges ⊤) :
    size (partition (I ∪ J)) ≤ size (partition I) + J.ncard := by
  have hfin := Set.toFinite J
  induction J, hfin using Set.Finite.induction_on with
  | empty => simp
  | @insert e S hn _ ih =>
    rw [Set.insert_subset_iff] at hJ
    rw [Set.union_insert, Set.ncard_insert_of_notMem hn]
    refine (increment hJ.1 (Set.union_subset hI hJ.2)).trans ?_
    have := ih hJ.2
    omega

theorem limit (hI : I ⊆ edges ⊤) : size (partition I) ≤ I.ncard := by
  simpa [empty] using (added (Set.empty_subset _) hI)

def Forest (I : Set (Edge s)) : Prop :=
  I ⊆ edges ⊤ ∧ size (partition I) = I.ncard

theorem forest_le (hJ : Forest J) (h : I ⊆ J) : Forest I := by
  have hI := h.trans hJ.1
  have he := added hI (show J \ I ⊆ edges ⊤ from Set.sdiff_subset.trans hJ.1)
  rw [Set.union_sdiff_cancel h,hJ.2] at he
  have := Set.ncard_sdiff_add_ncard_of_subset h
  refine ⟨hI,le_antisymm (limit hI) ?_⟩
  omega

theorem insert_forest (hI : Forest I) (he : e ∈ edges ⊤) (hn : e ∉ edges (partition I)) :
    Forest (insert e I) := by
  have hm : e ∉ I := fun h => hn (includes hI.1 h)
  exact ⟨Set.insert_subset he hI.1,by
    rw [rises he hn hI.1,hI.2,Set.ncard_insert_of_notMem hm]⟩

theorem extend (hi : Forest I) (hj : Forest J) (hc : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ Forest (insert e I) := by
  by_cases h : J ⊆ edges (partition I)
  · have := ordered_size (inside h)
    rw [hi.2,hj.2] at this
    exact (hc.not_ge this).elim
  obtain ⟨e,he,hn⟩ := Set.not_subset.mp h
  exact ⟨e,he,fun hh => hn (includes hi.1 hh),insert_forest hi (hj.1 he) hn⟩

def graph (s : ℕ) : Matroid (Edge s) :=
  (IndepMatroid.ofFinite (Set.toFinite (edges (⊤ : Part s))) Forest
    ⟨Set.empty_subset _,by rw [empty,Set.ncard_empty]⟩
    (fun _ _ hj hij => forest_le hj hij)
    (fun _ _ hi hj hlt => extend hi hj hlt)
    (fun _ hi => hi.1)).matroid

theorem ground (s : ℕ) : (graph s).E = edges ⊤ := rfl

theorem indep_iff (I : Set (Edge s)) : (graph s).Indep I ↔ Forest I := Iff.rfl

end Complete

end MatroidTests

end
end CommutingLifts
