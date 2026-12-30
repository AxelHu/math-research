module
public import CommutingLifts.MatroidTestsCliques
public import CommutingLifts.MatroidTestsCount
public import CommutingLifts.MatroidTestsClosure

/-!
# The positive binary evaluations of the one-cell tuples recover all spanning partitions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Rooks Bag

namespace Graphic

variable {s d : ℕ} (A B : Graphic s d) (o : OrderCode s)

/-- One box of each component and no shift. Only the equality
partition of the contents changes. -/
def profile (p : Part s) : ℤ :=
  binary 2 1 (A.psi ((Rooks.cliques o p).setting o) 2)

theorem profile_pos (p : Part s) :
    0 < A.profile o p ↔ A.M.closure (edges p) = A.M.E := by
  rw [profile, actual, expand]
  constructor
  · intro hp
    by_contra hn
    have hz (w : Clr s → Fin 2) :
        A.count ((Rooks.cliques o p).inversions o w) = 0 :=
      A.below _ (A.M.isFlat_closure _) hn <|
        (upper o p w).trans (A.M.subset_closure _ (A.toOnPairs.inside p))
    simp [hz] at hp
  intro he
  let m := (Rooks.cliques o p).inversions o (high o p)
  have hs : A.M.closure (used m) = A.M.E := by
    obtain ⟨q,hq⟩ := A.clique _ (A.M.isFlat_closure (used m))
    have hd : used m ⊆ A.M.E := (upper o p _).trans (A.toOnPairs.inside p)
    have hle := lower o p q (by rw [hq]; exact A.M.subset_closure _ hd)
    apply Matroid.ground_subset_closure_iff.mp
    rw [← he]
    exact Matroid.closure_subset_closure_of_subset_closure (hq ▸ edges_le.mpr hle)
  have hw (w : Clr s → Fin 2) : 0 < word 2 1 w := by
    unfold word
    induction (univ : Finset (Clr s)) using Finset.induction_on with
    | empty => rw [prod_empty]; decide
    | @insert i S hi ih =>
      rw [prod_insert hi]
      refine mul_pos ?_ ih
      generalize w i = a
      fin_cases a <;> decide
  exact sum_pos' (fun w _ => mul_nonneg (hw w).le (A.count_nonneg _))
    ⟨high o p, mem_univ _, mul_pos (hw _) (A.count_pos m hs)⟩

theorem bases_of_profile
    (h : ∀ p, 0 < B.profile o p → 0 < A.profile o p) :
    ∀ I, B.M.IsBase I → A.M.IsBase I := by
  intro I hI
  obtain ⟨p,hp⟩ := A.clique _ (A.M.isFlat_closure I)
  have hd := hI.subset_ground
  rw [B.ground, ← A.ground] at hd
  have hs : I ⊆ edges p := by rw [hp]; exact A.M.subset_closure I hd
  have he := (A.profile_pos o p).mp <| h p <| (B.profile_pos o p).mpr
    ((B.toOnPairs.reaches p).mpr ⟨I,hI,hs⟩)
  rw [hp, Matroid.closure_closure] at he
  refine Matroid.isBase_iff_indep_closure_eq.mpr ⟨?_,he⟩
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite I),
    ← A.M.eRk_closure_eq, he, A.M.eRk_ground, A.rank, hI.encard_eq_eRank, B.rank]

end Graphic

end MatroidTests

end
end CommutingLifts
