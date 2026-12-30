module
public import CommutingLifts.MatroidTestsSlides
public import CommutingLifts.MatroidTestsHyperplane
public import CommutingLifts.MatroidTestsCount

/-!
# A binary rook-strip inequality detects every nongraphic flat
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Bag

variable {s d : ℕ}

def indicator (B : Finset (Edge s)) := ∑ e ∈ B, one e

theorem indicator_used (B : Finset (Edge s)) : used (indicator B) = (B : Set _) := by
  ext i
  by_cases h : i ∈ B <;> simp [used, indicator, Finset.sum_apply, one, h]

namespace OnPairs

variable (A : OnPairs s d)

theorem slide_neg {e a b : Edge s} {m : Bag s} {H : Set (Edge s)} (hH : A.M.IsFlat H)
    (hn : H ≠ A.M.E) (hm : used m ⊆ H) (he : e ∈ H) (ha : a ∈ H)
    (hb : A.M.closure (insert b (used m)) = A.M.E) :
    slide A.count e a b m < 0 := by
  have h₁ := A.below (m + one a) hH hn (by
    rw [used_add, used_one]
    exact Set.union_subset hm (Set.singleton_subset_iff.mpr ha))
  have h₂ := A.below (m + (one a + one e)) hH hn (by
    simp only [used_add, used_one]
    exact Set.union_subset hm <| Set.union_subset (Set.singleton_subset_iff.mpr ha)
      (Set.singleton_subset_iff.mpr he))
  have h₃ := A.count_step (m + one b) e (by
    apply Matroid.ground_subset_closure_iff.mp
    rw [← hb, add_comm, insert_one]
    exact A.M.closure_mono (Set.subset_insert _ _))
  rw [slide, h₂, h₁, show m + (one e + one b) = one e + (m + one b) by ac_rfl]
  linarith

/-- The quotient property is forced by at most r + 2d - 2 cells for
positive rank. The bound is r for rank zero, where the property is automatic. -/
theorem clique_of_equal (o : OrderCode s)
    (h : Rooks.EqualAt o (s+1+2*(d-1)) A.count)
    (H : Set (Edge s)) (hH : A.M.IsFlat H) : ∃ p, edges p = H := by
  apply A.cliques hH.subset_ground
  intro a b c he ha hbc
  by_contra hn
  have hb : s(b,c) ∈ A.M.E := by rw [A.ground]; exact ⟨hbc,trivial⟩
  obtain ⟨B,hs,hg,hl,hx,hy⟩ := A.hyperplane hH hb hn
  have hne : slide A.count s(a,c) s(a,b) s(b,c) (indicator B) < 0 :=
    A.slide_neg (A.M.isFlat_closure B) hx
      (by rw [indicator_used]; exact A.M.subset_closure B hg) (hl he) (hl ha)
      (by rwa [indicator_used])
  have htop := hH.subset_ground
  rw [A.ground] at hg htop
  rw [show d - 1 = B.card by omega] at h
  exact hne.ne <| Rooks.finite_slide o A.count B id (fun _ hi => hg hi) h
    (htop ha).1 hbc (htop he).1

end OnPairs

end MatroidTests

end
end CommutingLifts
