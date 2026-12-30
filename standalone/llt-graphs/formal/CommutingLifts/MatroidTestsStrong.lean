module
public import CommutingLifts.MatroidTestsRankTools

/-!
# Quotient matroids and monotonicity of the rank gap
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

/-- M is a quotient of Q. Allow loops, parallel classes and rank zero. -/
structure Below : Prop where
  ground : M.E = Q.E
  closed : ∀ X, Q.closure X ⊆ M.closure X

namespace Below
variable {M Q} (h : Below M Q)

omit [Finite α] in
theorem of_flats (he : M.E = Q.E) (hf : ∀ F, M.IsFlat F → Q.IsFlat F) : Below M Q := by
  refine ⟨he,fun I => ?_⟩
  have hm := M.subset_closure (I ∩ M.E) Set.inter_subset_right
  rw [M.closure_inter_ground] at hm
  have heq := (hf _ (M.isFlat_closure I)).closure
  calc
    Q.closure I = Q.closure (I ∩ M.E) := by rw [he,Q.closure_inter_ground]
    _ ⊆ Q.closure (M.closure I) := Q.closure_mono hm
    _ = M.closure I := heq

include h

omit [Finite α] in
theorem flat (hI : M.IsFlat I) : Q.IsFlat I := by
  rw [Matroid.isFlat_iff_closure_eq]
  refine Set.Subset.antisymm ((h.closed I).trans hI.closure.le) (Q.subset_closure _ ?_)
  rw [← h.ground]
  exact hI.subset_ground

theorem unit_gap (I : Set α) (e : α) :
    r M (insert e I) + r Q I ≤ r Q (insert e I) + r M I := by
  by_cases hm : e ∈ M.E
  · by_cases hn : e ∈ M.closure I
    · rw [same M hn]
      have := mono Q (Set.subset_insert e I)
      omega
    rw [increase Q (h.ground ▸ hm) (fun he => hn (h.closed I he)),increase M hm hn]
    omega
  rw [r,M.eRk_insert_of_notMem_ground _ hm]
  have := mono Q (Set.subset_insert e I)
  unfold r at *
  omega

theorem gap (hIJ : I ⊆ J) : r M J + r Q I ≤ r Q J + r M I := by
  suffices ∀ X : Set α, r M (I ∪ X) + r Q I ≤ r Q (I ∪ X) + r M I by
    simpa only [Set.union_eq_self_of_subset_left hIJ] using this J
  intro X
  have hX := Set.toFinite X
  induction X, hX using Set.Finite.induction_on with
  | empty => simp [add_comm]
  | @insert e S _ _ ih =>
    rw [Set.union_insert]
    have := h.unit_gap (I ∪ S) e
    omega

end Below
end HRank

end MatroidTests

end
end CommutingLifts
