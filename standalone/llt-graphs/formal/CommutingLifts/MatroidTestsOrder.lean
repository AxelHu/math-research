module
public import CommutingLifts.MatroidTestsUniversal
public import CommutingLifts.MatroidTestsProfile

/-!
# One singleton per component is sufficient for the universal weak order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Grid

namespace Graphic

variable {s d : ℕ} (A B : Graphic s d)

def Dominates : Prop :=
  ∀ ⦃V C T : Type⦄ [Fintype V] [Fintype C] [Fintype T]
    [LinearOrder V] [LinearOrder C] [LinearOrder T]
    ⦃g : Grid V C T⦄ (D : g.Setting s) (n : ℕ),
      Positive (Fintype.card V) (A.psi D n - B.psi D n)

theorem profile_le (o : OrderCode s) (h : A.Dominates B) (p : Part s) :
    B.profile o p ≤ A.profile o p := by
  have he := (h ((Rooks.cliques o p).setting o) 2).binary_nonneg
  rw [map_sub] at he
  exact sub_nonneg.mp he

theorem numerical_order (o : OrderCode s) :
    A.Dominates B ↔ ∀ p, 0 < B.profile o p → 0 < A.profile o p := by
  refine ⟨fun h p he => he.trans_le (A.profile_le B o h p), fun h => ?_⟩
  intro V C T _ _ _ _ _ _ g D n
  exact weak_order D A B (A.bases_of_profile B o h) n

theorem universal_weak :
    A.Dominates B ↔ ∀ I, B.M.IsBase I → A.M.IsBase I := by
  let o : OrderCode s := Fintype.equivFinOfCardEq (by simp [Clr])
  refine ⟨fun h => A.bases_of_profile B o ((A.numerical_order B o).mp h), fun h => ?_⟩
  intro V C T _ _ _ _ _ _ g D n
  exact weak_order D A B h n

end Graphic

end MatroidTests

end
end CommutingLifts
