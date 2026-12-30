module
public import CommutingLifts.MatroidTestsRows
public import CommutingLifts.MatroidTestsPartial

/-!
# Exact columns and the highest rows of the flat complex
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

def row (j : ℕ) : Box K n where
  V u := B.family.Term (deg ((A u).setting c)) k K j
  edge e := Move.gradedMap S c B.family (M.forward e) k j

def quotient : Box K n where
  V u := B.family.Space S ((A u).setting c) k
  edge e := Move.top S c B.family (M.forward e) k

theorem row_commutes (j : ℕ) : (row M c S B k j).Commutes :=
  fun f g i z x => Move.graded_square S c B.family (M.forward f) k
    (M.forward i) (M.forward g) (M.forward z) (M.squares f g i z) j x

theorem quotient_commutes : (quotient M c S B k).Commutes :=
  fun f g i z x => Move.top_square S c B.family (M.forward f) k
    (M.forward i) (M.forward g) (M.forward z) (M.squares f g i z) x

def extend (j : ℕ) : (row M c S B k j).Family (polynomial M c S B j) :=
  fun u => B.family.put S (complex ((A u).setting c) K) (deg ((A u).setting c)) k j

def retract (j : ℕ) : (polynomial M c S B j).Family (row M c S B k j) :=
  fun u => B.family.get S (complex ((A u).setting c) K) (deg ((A u).setting c)) k j

theorem exact_row (hi : T.Lower B h) (hl : Local M c T)
    (j : ℕ) (hj : d < j+h) : Acyclic (row M c S B k (j+1)) := by
  apply acyclic_summand (F := extend M c S B k (j+1)) (G := retract M c S B k (j+1))
  · exact fun e x => (Move.realizes S c B.family (M.forward e) k _ x).symm
  · exact fun e x => (Move.retracts S c B.family (M.forward e) k _ x).symm
  · exact fun _ x => B.family.recover _ _ _ _ _ x
  · exact contractible M c S B hi hl j hj

def differential (j : ℕ) : (row M c S B k j).Family (row M c S B k (j+1)) :=
  fun u => B.family.diff S (complex ((A u).setting c) K) (deg ((A u).setting c)) k j

def project : (row M c S B k (d+1)).Family (quotient M c S B k) :=
  fun u => B.family.quotient S (complex ((A u).setting c) K) (deg ((A u).setting c)) k

theorem middle (j : ℕ) (hj : j < d) (u : Vertex n) :
    Function.Exact (differential M c S B k j u) (differential M c S B k (j+1) u) := by
  let H := complex ((A u).setting c) K
  let w := deg ((A u).setting c)
  have ht : H.Graded w := (A u).grid.grade _ _ _ (A u).ok
  intro x
  constructor
  · intro hx
    have hb := (B.family.summand S H w k ht).inherit_exactness (B.family.below S H)
    obtain ⟨y,hy⟩ := hb j hj x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    exact (B.family.finiteComplex S H w k ht).dd j y

end Changes

end MatroidTests

end
end CommutingLifts
