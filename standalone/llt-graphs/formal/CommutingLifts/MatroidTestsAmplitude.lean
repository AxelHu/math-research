module
public import CommutingLifts.MatroidTestsLayers
public import CommutingLifts.CollisionsMixedPositive

/-!
# Exactness above the transversal nullity on the actual top spaces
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

variable (k : ℕ)

def ladder (hi : T.Lower B h) (hl : Local M c T) :
    PartialLadder (quotient M c S B k) d h where
  bound := T.bound B hi
  row := row M c S B k
  step := differential M c S B k
  finish := project M c S B k
  sq := row_commutes M c S B k
  chain j := fun e x => (Move.chain S c B.family (M.forward e) k j x).symm
  end_map := fun e x => Move.on_class S c B.family (M.forward e) k x
  below := middle M c S B k
  last _ _ := Submodule.Quotient.mk_eq_zero _
  onto u := B.family.surj S (complex ((A u).setting c) K) (deg ((A u).setting c)) k
  upper j _ hj := exact_row M c S B k hi hl j hj

/-- In any internal degree there is no cohomology above n-h, where h
is any lower bound for the ranks of all transversals. -/
theorem amplitude (hi : T.Lower B h) (hl : Local M c T) (p : ℕ) (hp : n-h < p)
    (x : (quotient M c S B k).All) (hx : (quotient M c S B k).proj p x = x)
    (dx : (quotient M c S B k).diff x = 0) :
    ∃ y, (quotient M c S B k).diff y = x :=
  (ladder M c S B k hi hl).exact p (by omega) x hx dx

theorem resolved (hi : T.Independent B) (hl : Local M c T) :
    Resolved (quotient M c S B k) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Resolved]
    refine ⟨?_,fun b => ih (M.side b) (Groups.tail_independent B hi) (side_local c hl b)⟩
    intro p hp
    exact amplitude M c S B k ((T.independent_iff B).mp hi) hl p (by omega)

end Changes

end MatroidTests

end
end CommutingLifts
