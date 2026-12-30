module
public import CommutingLifts.CollisionsForestExact
public import CommutingLifts.CollisionsMixedPositive

/-!
# A simultaneous interpretation of every Schur coefficient of the mixed cumulant difference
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

open Coordinate

variable (M : Board A K) (c : I → Clr s)


open Alternant Polynomial
variable {M} [CharZero K] (Z : M.Labels U)

def representation (d : ℕ) : Staircase.Action U (M.quotient c d) where
  atV u := Types.change (Z.e u) (((A u).setting c).rep d K)
  intertwines g := fun e x => (M.forward e).equivariant c d _ _ (Z.act e g) x
  finite u := by
    change Module.Finite K (((A u).setting c).RSpace d K)
    exact (((A u).setting c).LLT_product K).choose_spec.1 d

variable [Fintype U]

def readCoefficient (a : Fin m → ℕ) (d : ℕ) : MvPolynomial (Fin m) ℤ[X] →+ ℤ :=
  (Polynomial.lcoeff ℤ d).toAddMonoidHom.comp (Cumulative.coeff a)

include Z

/-- A degree-by-degree identity with the joint kernel on actual
representations. No hypothesis on multiplicities is used. -/
theorem coefficient (hi : Independent E) (hl : M.Local c E)
    (a : Fin m → ℕ) (ha : Antitone a) (d : ℕ) :
    (schurCoeff a (difference (fun u => ((A u).setting c).cumulant m))).coeff d =
      Types.score (M.representation c Z d).start a := by
  change readCoefficient a d (difference _) = _
  rw [← difference_map,← Staircase.Action.score _ (M.quotient_commutes c d)
    (M.resolved c d hi hl) ha]
  apply congrArg difference
  funext u
  change (schurCoeff a (((A u).setting c).cumulant m)).coeff d =
    Types.score (Types.change (Z.e u) (((A u).setting c).rep d K)) a
  rw [Motion.score_cumulant _ K a ha,Types.change_score]

theorem cumulative (hi : Independent E) (hl : M.Local c E) (m : ℕ) :
    Cumulative.Positive (Fintype.card U) 0
      (difference (fun u => ((A u).setting c).cumulant m)) := by
  apply Cumulative.positive
  · apply Cumulative.mixed
    intro u
    rw [Fintype.card_congr (Z.e u)]
    exact Motion.expanded_cumulant _ _
  · intro a ha d
    rw [M.coefficient c Z hi hl a ha]
    have := (M.representation c Z d).start_finite
    exact Types.positive _ ha

end Board
end Forest

end Collisions

end
end CommutingLifts
