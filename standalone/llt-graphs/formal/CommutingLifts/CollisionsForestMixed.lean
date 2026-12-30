module
public import CommutingLifts.CollisionsForestTree

/-!
# Both mixed differences for a realized forest of arbitrary filtration changes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Cumulants.Cube Cumulants.Cube.Vertex
open Equiv Matrix Module Finset
open scoped Classical
universe u

attribute [local instance high] Split.regionEq
namespace Forest
open Regular Labelled Motion.Arrow Staircase

variable {I U : Type u} [LinearOrder I] {n s t m : ℕ} {K : Type*} [Field K]
    {A : Vertex n → Labelled I} {c : I → Clr s} {E : Edges s n}


namespace Board
variable [CharZero K] [Fintype U] {M : Board A K} (Z : M.Labels U)
open Polynomial

include Z

/-- The two mixed differences with their exact normalizations. The
ordinary quotient is itself a mixed cumulant, after a suitable coarsening
of the colors. In particular its positivity uses the same joint kernel. -/
theorem mixed (hi : Independent E) (hl : M.Local c E) (m : ℕ) :
    Cumulative.Positive (Fintype.card U) 0
      (difference (fun u => ((A u).setting c).cumulant m)) ∧
    Cumulative.Positive (Fintype.card U) n
      (difference (fun u => (A u).base.llt (fun _ => True) m)) ∧
    ∃ q : Clr s → Clr n, Function.Surjective q ∧ Independent (moveAlong E q) ∧
      difference (fun u => (A u).base.llt (fun _ => True) m) =
        MvPolynomial.C ((X-1)^n : ℤ[X]) *
          difference (fun u => ((A u).setting (q ∘ c)).cumulant m) := by
  obtain ⟨q,hq,ht⟩ := compress hi
  have hw : M.Local (q ∘ c) (moveAlong E q) := M.recolor hl q
  have he := tree_identity Z ht hw m
  exact ⟨M.cumulative c Z hi hl m,Cumulative.factor (M.cumulative _ Z ht hw m) he,
    q,hq,ht,he⟩

end Board
end Forest

end Collisions

end
end CommutingLifts
