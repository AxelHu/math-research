module
public import CommutingLifts.MatroidTestsStrong
public import CommutingLifts.MatroidTestsForest
public import CommutingLifts.CumulantsConnectedCounts

/-!
# The finite rank of a partition of vertices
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

@[instance_reducible] def partition (I : Set (Edge s)) : Part s := sInf {p | I ⊆ edges p}

theorem includes (hI : I ⊆ edges ⊤) : I ⊆ edges (partition I) := by
  intro e he
  induction e using Sym2.inductionOn with
  | mk a b =>
    exact (edge_mem _ _ _).mpr ⟨((edge_mem _ _ _).mp (hI he)).1,
      fun p h => ((edge_mem p _ _).mp (h he)).2⟩

theorem inside {p : Part s} (h : I ⊆ edges p) : partition I ≤ p :=
  sInf_le (show p ∈ {q | I ⊆ edges q} from h)

theorem ordered (h : I ⊆ J) (hJ : J ⊆ edges ⊤) : partition I ≤ partition J :=
  inside (h.trans (includes hJ))

theorem partition_edges (p : Part s) : partition (edges p) = p := by
  refine le_antisymm (inside (Set.Subset.refl _)) (edges_le.mp (includes ?_))
  exact edges_le.mpr le_top

def size (p : Part s) := s+1-blocks p

theorem cap (p : Part s) : blocks p ≤ s+1 := by
  have h := Fintype.card_quotient_le p
  simpa [Clr] using (show blocks p ≤ Fintype.card (Clr s) from h)

theorem ordered_size {p q : Part s} (h : p ≤ q) : size p ≤ size q := by
  rcases h.eq_or_lt with e|l
  · rw [e]
  exact Nat.sub_le_sub_left (block_drop _ _ l).le _

theorem strict {p q : Part s} (h : p < q) : size p < size q := by
  have := cap p
  have := block_drop _ _ h
  unfold size
  omega

theorem zero_size : size (⊥ : Part s) = 0 := by
  have he : (⊥ : Part s) = Setoid.ker id := rfl
  rw [size,he,blocks,Fintype.card_congr (Setoid.quotientKerEquivOfSurjective _
      Function.surjective_id)]
  simp [Clr]

theorem increment (he : e ∈ edges ⊤) (hI : I ⊆ edges ⊤) :
    size (partition (insert e I)) ≤ size (partition I) + 1 := by
  induction e using Sym2.inductionOn with
  | mk a b =>
    obtain ⟨η,hl,ha,hb⟩ := Multigraph.add_edge (partition I) a b
    have hi : insert s(a,b) I ⊆ edges η := Set.insert_subset
      ((edge_mem η a b).mpr ⟨((edge_mem _ _ _).mp he).1, ha⟩)
      ((includes hI).trans (edges_le.mpr hl))
    refine (ordered_size (inside hi)).trans ?_
    unfold size
    omega

theorem rises (he : e ∈ edges ⊤) (hn : e ∉ edges (partition I)) (hI : I ⊆ edges ⊤) :
    size (partition (insert e I)) = size (partition I) + 1 := by
  refine le_antisymm (increment he hI) (strict (lt_of_le_not_ge
    (ordered (Set.subset_insert ..) (Set.insert_subset he hI)) ?_))
  intro hl
  exact hn (edges_le.mpr hl (includes (Set.insert_subset he hI) (Set.mem_insert _ _)))

end Complete

end MatroidTests

end
end CommutingLifts
