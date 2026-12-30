module
public import CommutingLifts.MatroidTestsHiggs

/-!
# The rank formula and the two strong maps of every Higgs lift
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

variable {M Q} (h : Below M Q) (k : ℕ)

/-- The lift has the smaller of the two proposed finite ranks on every set. -/
theorem ranks (X : Set α) : r (build k h) X = min (r Q X) (r M X+k) := by
  obtain ⟨I,hI⟩ := (build k h).exists_isBasis' X
  have hcard : r (build k h) X = I.ncard := by
    rw [r,hI.eRk_eq_encard,← Set.coe_ncard_eq_encard,ENat.toNat_natCast]
  have hi := (build_iff h k I).mp hI.indep
  rw [hcard]
  refine le_antisymm (le_min ?_ ?_) ?_
  · rw [← (indep Q I).mp hi.1]
    exact mono _ hI.subset
  · exact hi.2.trans (Nat.add_le_add_right (mono M hI.subset) k)
  by_contra! hn
  have hX : r M (X ∩ Q.E) = r M X := by
    rw [r,← h.ground,M.eRk_inter_ground]
    rfl
  obtain ⟨e,he,hn,hi'⟩ := grow h k hi (show X ∩ Q.E ⊆ Q.E from Set.inter_subset_right)
    (by rw [r,Q.eRk_inter_ground]; exact hn.trans_le (min_le_left ..))
    (by rw [hX]; exact hn.trans_le (min_le_right ..))
  have hl : (insert e I).ncard ≤ r (build k h) X := by
    rw [← (indep (build k h) _).mp ((build_iff h k _).mpr hi')]
    exact mono _ (Set.insert_subset he.1 hI.subset)
  rw [hcard,Set.ncard_insert_of_notMem hn] at hl
  omega

theorem higher : Below (build k h) Q := by
  refine ⟨rfl,fun X e he => ?_⟩
  have heQ := Q.closure_subset_ground X he
  apply (mem_iff (build k h) (show e ∈ (build k h).E from heQ)).mpr
  rw [ranks,ranks,same Q he,same M (h.closed X he)]

theorem lower : Below M (build k h) := by
  refine ⟨h.ground,fun X e he => ?_⟩
  by_contra hn
  have heQ : e ∈ Q.E := (build k h).closure_subset_ground X he
  have eq := same (build k h) he
  rw [ranks,ranks,increase M (h.ground.symm ▸ heQ) hn,
    increase Q heQ (fun hl => hn (h.closed X hl))] at eq
  omega

end HRank

end MatroidTests

end
end CommutingLifts
