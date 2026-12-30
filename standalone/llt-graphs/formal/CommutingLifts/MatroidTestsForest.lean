module
public import CommutingLifts.MatroidTestsEdges

/-!
# An explicit forest inside each partition controls the quotient rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Graphic

variable {s d : ℕ} (A : Graphic s d)

def roots (p : Part s) : Set (Clr s) := Set.range (@Quotient.out _ p)

def target (p : Part s) (i : Clr s) := (Quotient.mk p i).out

theorem root_relation (p : Part s) (i j : Clr s) (h : p i j) :
    target p i = target p j := congrArg Quotient.out (Quotient.sound h)

theorem to_root (p : Part s) (i) : p i (target p i) := p.symm (Quotient.mk_out i)

theorem target_eq (p : Part s) (i) : target p i = i ↔ i ∈ roots p := by
  constructor
  · exact fun h => ⟨Quotient.mk p i, h⟩
  · rintro ⟨q,rfl⟩
    exact congrArg Quotient.out q.out_eq

def forest (p : Part s) : Set (Edge s) :=
  Set.range (fun i : ↥(roots p)ᶜ => s(i.val,target p i.val))

theorem forest_le (p q : Part s) : forest p ⊆ edges q ↔ p ≤ q := by
  constructor
  · intro h i j hij
    have pair (x) : q x (target p x) := by
      by_cases hr : x ∈ roots p
      · rw [(target_eq p x).mpr hr]
      exact ((edge_mem q _ _).mp (h ⟨⟨x,hr⟩,rfl⟩)).2
    have he := pair i
    rw [root_relation p i j hij] at he
    exact q.trans he (q.symm (pair j))
  · rintro h _ ⟨i,rfl⟩
    exact (edge_mem q _ _).mpr ⟨fun e => i.prop ((target_eq p _).mp e.symm),
      h (to_root p i.val)⟩

theorem few (p : Part s) : (forest p).encard ≤ ↑(s+1-blocks p) := by
  have hc : Fintype.card ↥(roots p) = blocks p :=
    (Fintype.card_congr (show Quotient p ≃ ↥(roots p) from
      Equiv.ofInjective _ Quotient.out_injective)).symm
  have ht : Fintype.card ↥(roots p)ᶜ = s+1-blocks p := by
    rw [Fintype.card_compl_set, hc, Fintype.card_option, Fintype.card_fin]
  let f := fun i : ↥(roots p)ᶜ => s(i.val,target p i.val)
  have he : Set.ncard (forest p) ≤ Fintype.card ↥(roots p)ᶜ := by
    rw [← Set.fintypeCard_eq_ncard]
    exact Fintype.card_le_of_surjective (Set.rangeFactorization f)
      Set.rangeFactorization_surjective
  rw [ht] at he
  rw [← Set.coe_ncard_eq_encard]
  exact_mod_cast he

theorem forest_closure (p : Part s) : A.M.closure (forest p) = A.M.closure (edges p) := by
  refine le_antisymm (A.M.closure_mono ((forest_le _ _).mpr le_rfl)) ?_
  obtain ⟨q,hq⟩ := A.clique _ (A.M.isFlat_closure (forest p))
  have hr : forest p ⊆ A.M.E :=
    ((forest_le p p).mpr le_rfl).trans (A.toOnPairs.inside p)
  have hpq := (forest_le p q).mp (hq.symm ▸ A.M.subset_closure _ hr)
  apply Matroid.closure_subset_closure_of_subset_closure
  rw [← hq]
  exact edges_le.mpr hpq

theorem rank_bound (p : Part s) : A.M.eRk (edges p) ≤ ↑(s+1-blocks p) := by
  rw [← A.M.eRk_closure_eq (edges p), ← A.forest_closure, A.M.eRk_closure_eq]
  exact (A.M.eRk_le_encard _).trans (few p)

end Graphic

end MatroidTests

end
end CommutingLifts
