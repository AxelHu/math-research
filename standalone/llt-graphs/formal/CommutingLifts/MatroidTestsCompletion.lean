module
public import CommutingLifts.MatroidTestsGroups
public import CommutingLifts.MatroidTestsHyperplane

/-!
# A minimal spanning completion with the exact excess rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Groups

variable {s d n : ℕ} (T : Groups s n) (A : Graphic s d)

def height (x : Fin n → Edge s) :=
  (A.M.eRk (Set.range x)).toNat

theorem count_height (x : Fin n → Edge s) :
    height A x = (Set.range x).ncard ↔ A.M.Indep (Set.range x) := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _),
    ← Set.coe_ncard_eq_encard]
  have hr := (A.M.isRkFinite_of_finite (Set.toFinite (Set.range x))).eRk_lt_top.ne
  rw [← ENat.natCast_toNat_eq_self.mpr hr]
  exact Nat.cast_inj.symm

theorem height_le {x : Fin n → Edge s} (hx : T.transversal x) :
    height A x ≤ n := by
  exact ENat.toNat_le_of_le_natCast ((A.M.eRk_le_encard _).trans (T.count hx).le)

/-- A completion minimal among spanning sets containing the prescribed
transversal. Every new edge is forced if the transversal is kept. -/
structure Completion (A : Graphic s d) (x : Fin n → Edge s) where
  carrier : Set (Edge s)
  inside : carrier ⊆ A.M.E
  contains : Set.range x ⊆ carrier
  full : A.M.closure carrier = A.M.E
  minimal : ∀ Y, Set.range x ⊆ Y → Y ⊆ carrier → A.M.closure Y = A.M.E → carrier ⊆ Y
  size : carrier.ncard + height A x = d + n

theorem complete {x : Fin n → Edge s} (hx : T.transversal x) :
    Nonempty (Completion A x) := by
  have hxE := T.included A hx
  obtain ⟨I,hI⟩ := A.M.exists_isBasis _ hxE
  obtain ⟨B,hB,hi⟩ := hI.indep.exists_isBase_superset
  have inI : Set.range x ⊆ A.M.closure I := by
    rw [hI.closure_eq_closure]
    exact A.M.subset_closure _ hxE
  have forced (b : Edge s) (hb : b ∈ B) (hn : b ∉ I) :
      Set.range x ⊆ A.M.closure (B \ {b}) := by
    apply inI.trans (A.M.closure_mono _)
    intro i hi'
    exact ⟨hi hi',fun hh => hn ((show i = b from hh) ▸ hi')⟩
  have he : B ∩ Set.range x = I := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter hi hI.subset)
    intro b hb
    by_contra hn
    exact hB.indep.notMem_closure_sdiff_of_mem hb.1 (forced b hb.1 hn hb.2)
  refine ⟨B ∪ Set.range x, Set.union_subset hB.subset_ground hxE,
    Set.subset_union_right,?_,?_,?_⟩
  · exact Set.Subset.antisymm (A.M.closure_subset_ground _) (by
      rw [← hB.closure_eq]
      exact A.M.closure_mono Set.subset_union_left)
  · intro Y ht hY hs
    apply Set.union_subset _ ht
    intro b hb
    by_contra hn
    have hni : b ∉ I := fun h => hn (ht (hI.subset h))
    have hy : Y ⊆ A.M.closure (B \ {b}) := by
      intro i hy
      rcases hY hy with hi'|hi'
      · apply A.M.subset_closure _ (Set.sdiff_subset.trans hB.subset_ground)
        exact ⟨hi',fun hi => hn ((show i = b from hi) ▸ hy)⟩
      · exact forced b hb hni hi'
    apply hB.indep.notMem_closure_sdiff_of_mem hb
    exact Matroid.closure_subset_closure_of_subset_closure hy (hs.symm ▸ hB.subset_ground hb)
  · have hcard : (Set.range x).ncard = n := by
      have hh := T.count hx
      rw [← Set.coe_ncard_eq_encard] at hh
      exact_mod_cast hh
    have hsize : height A x = I.ncard := by
      rw [height, ← A.M.eRk_closure_eq, ← hI.closure_eq_closure, A.M.eRk_closure_eq,
        hI.indep.eRk_eq_encard, ← Set.coe_ncard_eq_encard, ENat.toNat_natCast]
    rw [hsize, ← he, Set.ncard_union_add_ncard_inter, A.toOnPairs.base_size hB, hcard]

end Groups

end MatroidTests

end
end CommutingLifts
