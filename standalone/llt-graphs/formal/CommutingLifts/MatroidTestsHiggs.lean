module
public import CommutingLifts.MatroidTestsStrong

/-!
# Independent sets and augmentation for the Higgs lift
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

variable (Q : Matroid α)

def Good (k : ℕ) (I : Set α) : Prop := Q.Indep I ∧ I.ncard ≤ r M I + k

lemma subset {k : ℕ} (hJ : Good M Q k J) (hIJ : I ⊆ J) : Good M Q k I := by
  refine ⟨hJ.1.subset hIJ, ?_⟩
  have he := M.eRk_le_eRk_add_eRk_sdiff hIJ
  have hl := M.eRk_le_encard (J \ I)
  have ha := Set.ncard_sdiff_add_ncard_of_subset hIJ
  have he' : r M J ≤ r M I + (J \ I).ncard := by
    rw [← cast,← cast M I] at he
    rw [← Set.coe_ncard_eq_encard] at hl
    exact_mod_cast he.trans (add_le_add le_rfl hl)
  have := hJ.2
  omega

variable {M Q} (h : Below M Q) (k : ℕ)

include h in
theorem grow (hi : Good M Q k I) (hJ : J ⊆ Q.E)
    (hq : I.ncard < r Q J) (hm : I.ncard < r M J + k) :
    ∃ e ∈ J, e ∉ I ∧ Good M Q k (insert e I) := by
  by_cases l : I.ncard < r M I + k
  · rw [← (indep Q I).mp hi.1] at hq
    obtain ⟨e,he,hn,hg⟩ := gain Q hq
    refine ⟨e,he,hn,(indep Q _).mpr ?_,?_⟩
    · rw [Set.ncard_insert_of_notMem hn,hg,(indep Q I).mp hi.1]
    · rw [Set.ncard_insert_of_notMem hn]
      have := mono M (Set.subset_insert e I)
      omega
  obtain ⟨e,he,hn,hg⟩ := gain M (I := I) (J := J) (by omega)
  have hnc : e ∉ Q.closure I := by
    intro he'
    rw [same M (h.closed I he')] at hg
    omega
  refine ⟨e,he,hn,hi.1.insert_indep_iff.mpr (.inl ⟨hJ he,hnc⟩),?_⟩
  rw [Set.ncard_insert_of_notMem hn,hg]
  have := hi.2
  omega

def build (h : Below M Q) : Matroid α :=
  (IndepMatroid.ofFinite (Set.toFinite Q.E) (Good M Q k)
    ⟨Q.empty_indep,by simp⟩
    (fun _ _ hJ hij => subset M Q hJ hij)
    (fun _ _ hi hj hij => grow h k hi hj.1.subset_ground
      (by rwa [(indep Q _).mp hj.1]) (hij.trans_le hj.2))
    (fun _ hi => hi.1.subset_ground)).matroid

theorem build_ground : (build k h).E = Q.E := rfl

theorem build_iff (I : Set α) : (build k h).Indep I ↔ Good M Q k I := Iff.rfl

end HRank

end MatroidTests

end
end CommutingLifts
