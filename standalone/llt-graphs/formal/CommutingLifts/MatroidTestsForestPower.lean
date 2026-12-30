module
public import CommutingLifts.MatroidTestsFullGraphic
public import CommutingLifts.MatroidTestsNormalize

/-!
# An exact criterion for divided mixed positivity on all graphic forests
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

theorem graphic_rank (hi : I ⊆ edges ⊤) :
    r (graph s) I = size (partition I) := by
  obtain ⟨J,hj⟩ := (graph s).exists_isBasis _ hi
  have hf := (indep_iff J).mp hj.indep
  have hIJ : I ⊆ edges (partition J) := by
    intro e he
    by_contra hn
    have hx := insert_forest hf (hi he) hn
    have hm := (indep_iff _).mpr hx
    exact hn (includes hf.1 (hj.mem_of_insert_indep he hm))
  have he := le_antisymm (inside hIJ) (ordered hj.subset hi)
  rw [he,hf.2,r,hj.eRk_eq_encard,← Set.coe_ncard_eq_encard,ENat.toNat_natCast]

theorem graphic_closure (hi : I ⊆ edges ⊤) :
    (graph s).closure I = edges (partition I) := by
  ext e
  by_cases he : e ∈ edges ⊤
  · rw [mem_iff _ (show e ∈ (graph s).E from he),graphic_rank (Set.insert_subset he hi),
      graphic_rank hi]
    constructor
    · intro h
      by_contra hn
      rw [rises he hn hi] at h
      omega
    · exact fun h => ordered_size (inside (Set.insert_subset h (includes hi)))
  · exact iff_of_false (fun h => he ((graph s).closure_subset_ground _ h))
      (fun h => he (edges_le.mpr le_top h))

def full (s : ℕ) : Graphic s s where
  M := graph s
  ground := rfl
  rank := by
    rw [← Matroid.eRk_ground,← HRank.cast,ground,graphic_rank (Set.Subset.refl _),
      partition_edges,size,ChainWeight.one_block]
    simp
  clique X hx := ⟨partition X,(graphic_closure hx.subset_ground).symm.trans hx.closure⟩

theorem quotient {d : ℕ} (A : Graphic s d) : Below A.M (full s).M := by
  refine Below.of_flats A.ground ?_
  intro X hx
  obtain ⟨p,rfl⟩ := A.clique _ hx
  rw [Matroid.isFlat_iff_closure_eq]
  change (graph s).closure (edges p) = _
  rw [graphic_closure (edges_le.mpr le_top),partition_edges]

end Complete

namespace Groups
variable {s n d : ℕ} (T : Groups s n) (A : Graphic s d) (k : ℕ)

def Forest : Prop := ∀ x, T.transversal x → Complete.Forest (Set.range x)

/-- The uniform division theorem needs no given quotient or matroid
besides A. A forest here is tested by counting connected components. -/
theorem forest_criterion (hf : T.Forest) :
    T.Divides A k ↔ T.Nullity A k :=
  T.normal_form A k (Complete.full s) (Complete.quotient A) hf

theorem forest_test (o : OrderCode s) (hf : T.Forest) :
    T.Test A k o ↔ T.Nullity A k :=
  T.normal_test A k (Complete.full s) (Complete.quotient A) hf o

end Groups

end MatroidTests

end
end CommutingLifts
