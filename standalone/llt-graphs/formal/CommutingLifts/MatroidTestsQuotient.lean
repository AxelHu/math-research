module
public import CommutingLifts.MatroidTestsForest
public import CommutingLifts.MatroidTestsClosure
public import CommutingLifts.MatroidTestsSpanning

/-!
# From ordinary matroid bases to the weak order and the labelled spanning test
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

def family : Flats s d A.Node where
  label a := a.val
  close := A.close
  gc := A.gc
  fixed := A.fixed
  cover p hp he := by
    have h := A.rank_bound p
    rw [← A.M.eRk_closure_eq (edges p), (A.reaches p).mp he, A.M.eRk_ground, A.rank] at h
    have ht : d ≤ s+1-blocks p := by exact_mod_cast h
    have hh := Fintype.card_quotient_le p
    rw [Fintype.card_option, Fintype.card_fin] at hh
    change blocks p ≤ s+1 at hh
    omega
  rank := A.size
  strict := A.strict
  bound := A.bound

variable (B : Graphic s d)

theorem stronger (h : ∀ I, B.M.IsBase I → A.M.IsBase I) :
    A.family.Stronger B.family := by
  intro p he
  obtain ⟨I,hI,hp⟩ := (B.toOnPairs.reaches p).mp ((B.reaches p).mp he)
  exact (A.reaches p).mpr ((A.toOnPairs.reaches p).mpr ⟨I,h I hI,hp⟩)

end Graphic

open Multigraph

/-- Erase multiplicities only to test closure. All selections of
parallel copies and all selected loops still count in the exponent. -/
def support {s : ℕ} {E : Type*} (x y : E → Clr s) (J : Finset E) : Set (Edge s) :=
  {e | ∃ i ∈ J, x i ≠ y i ∧ s(x i, y i) = e}

variable {s d : ℕ} {E : Type*} (x y : E → Clr s) (J : Finset E)

theorem support_le (p : Part s) :
    support x y J ⊆ edges p ↔ components x y J ≤ p := by
  rw [Multigraph.components_le]
  constructor
  · intro h i hi
    by_cases ht : x i = y i
    · rw [ht]
    exact ((edge_mem p _ _).mp (h ⟨i, hi, ht, rfl⟩)).2
  · rintro h _ ⟨i,hi,hne,rfl⟩
    exact (edge_mem p _ _).mpr ⟨hne,h i hi⟩

namespace Graphic
variable (A : Graphic s d)

theorem support_closure :
    A.M.closure (support x y J) = A.M.closure (edges (components x y J)) := by
  refine le_antisymm (A.M.closure_mono ((support_le x y J _).mpr le_rfl)) ?_
  obtain ⟨p,hp⟩ := A.clique _ (A.M.isFlat_closure (support x y J))
  have hr : support x y J ⊆ A.M.E := by
    rw [A.ground]
    exact (support_le x y J _).mpr le_top
  have hpq := (support_le x y J p).mp (hp.symm ▸ A.M.subset_closure _ hr)
  apply Matroid.closure_subset_closure_of_subset_closure
  rw [← hp]
  exact edges_le.mpr hpq

theorem criterion :
    A.family.spans x y J ↔ A.M.closure (support x y J) = A.M.E := by
  rw [A.support_closure]
  exact A.reaches _

end Graphic

end MatroidTests

end
end CommutingLifts
