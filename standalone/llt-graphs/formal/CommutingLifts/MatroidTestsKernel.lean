module
public import CommutingLifts.MatroidTestsAmplitude
public import CommutingLifts.MatroidTestsStatement

/-!
# Every mixed Schur coefficient as a multiplicity on the common kernel
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

universe u

open Equiv Matrix Coordinate Stock Restrictions Cube Cube.Vertex
open Collisions Collisions.Regular Collisions.Labelled Collisions.Motion
open Collisions.Motion.Arrow Collisions.Staircase Collisions.Forest
attribute [local instance high] Collisions.Split.regionEq

namespace Changes

variable {s d n h : ℕ} {I U : Type u} [LinearOrder I] {K : Type*} [Field K]
    {A : Vertex n → Labelled I} (M : Board A K) (c : I → Clr s)
    (S : Slice K s d) (B C : Graphic s d) {T : Groups s n}

open Alternant Polynomial
open scoped Flats

variable [CharZero K] {M} (Z : M.Labels U) {m : ℕ}

def representation (k : ℕ) : Action U (quotient M c S B k) where
  atV u := Types.change (Z.e u) (B.family.rep S ((A u).setting c) k)
  intertwines g := fun e x => Move.equivariant S c B.family (M.forward e) k _ _ (Z.act e g) x
  finite u := by
    change Module.Finite K (B.family.Space S ((A u).setting c) k)
    infer_instance

def mixed (A : Vertex n → Labelled I) (c : I → Clr s) (B : Graphic s d) (m : ℕ) :=
  difference (fun u => B.psi ((A u).setting c) m)

def reader (a : Fin m → ℕ) (k : ℕ) : MvPolynomial (Fin m) ℤ[X] →+ ℤ :=
  (Polynomial.lcoeff ℤ k).toAddMonoidHom.comp (Cumulative.coeff a)

variable [Fintype U]
include Z

omit [CharZero K] in
theorem expansion (m : ℕ) :
    Cumulative.Expanded (Fintype.card U) (mixed A c B m) := by
  apply Cumulative.mixed
  intro u
  rw [Fintype.card_congr (Z.e u), B.psi_eq]
  have he := (B.positivity ((A u).setting c) m).2.1
  rw [B.psi_eq] at he
  exact Cumulative.expanded_enumeration _ he

/-- The mixed Schur coefficient is a multiplicity on the joint kernel. -/
theorem coefficient (hi : T.Independent B) (hl : Local M c T)
    (a : Fin m → ℕ) (ha : Antitone a) (k : ℕ) :
    (schurCoeff a (mixed A c B m)).coeff k =
      Types.score (representation c S B Z k).start a := by
  change reader a k (difference _) = _
  rw [← difference_map, ← Action.score _ (quotient_commutes M c S B k)
    (resolved M c S B k hi hl) ha]
  apply congrArg difference
  funext u
  change (schurCoeff a (B.psi ((A u).setting c) m)).coeff k =
    Types.score (Types.change (Z.e u) (B.family.rep S ((A u).setting c) k)) a
  rw [B.psi_eq, B.family.schur_formula _ S, Types.change_score]
  rfl

end Changes

end MatroidTests

end
end CommutingLifts
