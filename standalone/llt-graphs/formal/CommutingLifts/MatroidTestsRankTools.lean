module
public import CommutingLifts.MatroidTestsEdges
public import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# Finite ranks, one-element changes and closure tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions
open scoped ENat

namespace HRank

variable {α : Type*} [Finite α] (M : Matroid α) {I J : Set α} {e : α}

def r (I : Set α) : ℕ := (M.eRk I).toNat

theorem cast (I : Set α) : (r M I : ℕ∞) = M.eRk I :=
  ENat.natCast_toNat_eq_self.mpr (M.isRkFinite_of_finite (Set.toFinite I)).eRk_lt_top.ne

theorem mono (h : I ⊆ J) : r M I ≤ r M J := by
  have := M.eRk_mono h
  rw [← cast,← cast M J] at this
  exact_mod_cast this

theorem limit (I : Set α) : r M I ≤ I.ncard := by
  have := M.eRk_le_encard I
  rw [← cast,← Set.coe_ncard_eq_encard] at this
  exact_mod_cast this

theorem indep (I : Set α) : M.Indep I ↔ r M I = I.ncard := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _),
    ← cast,← Set.coe_ncard_eq_encard,Nat.cast_inj]

theorem step (I : Set α) (e : α) : r M (insert e I) ≤ r M I + 1 := by
  have := M.eRk_insert_le_add_one e I
  rw [← cast,← cast M I] at this
  exact_mod_cast this

theorem increase (he : e ∈ M.E) (hn : e ∉ M.closure I) :
    r M (insert e I) = r M I + 1 := by
  have := Matroid.eRk_insert_eq_add_one (M := M) (X := I) (e := e) ⟨he,hn⟩
  rw [← cast,← cast M I] at this
  exact_mod_cast this

theorem same (he : e ∈ M.closure I) : r M (insert e I) = r M I := by
  refine le_antisymm ?_ (mono M (Set.subset_insert ..))
  have h' := M.eRk_mono (show insert e I ⊆ M.closure I ∪ I from
    Set.insert_subset (Or.inl he) Set.subset_union_right)
  rw [M.eRk_union_closure_left_eq,Set.union_self,← cast,← cast M I] at h'
  exact_mod_cast h'

theorem mem_iff (he : e ∈ M.E) :
    e ∈ M.closure I ↔ r M (insert e I) ≤ r M I := by
  refine ⟨fun h => (same M h).le,fun h => ?_⟩
  by_contra hn
  rw [increase M he hn] at h
  omega

theorem gain (h : r M I < r M J) :
    ∃ e ∈ J, e ∉ I ∧ r M (insert e I) = r M I + 1 := by
  have h' : M.eRk I < M.eRk J := by rw [← cast,← cast M J]; exact_mod_cast h
  obtain ⟨e,⟨he,hn⟩,hs⟩ := Matroid.exists_eRk_insert_eq_add_one_of_lt h'
  rw [← cast,← cast M I] at hs
  exact ⟨e,he,hn,by exact_mod_cast hs⟩

end HRank

end MatroidTests

end
end CommutingLifts
