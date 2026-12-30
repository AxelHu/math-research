module
public import CommutingLifts.CollisionsForestRows

/-!
# The signed comparison cube on the actual cumulant representations is exact above zero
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


variable (d : ℕ)

def row (j : ℕ) : Box K n where
  V u := term ((A u).setting c) K d j
  edge e := (M.forward e).grade c d j

def quotient : Box K n where
  V u := ((A u).setting c).RSpace d K
  edge e := (M.forward e).top c d

theorem row_commutes (j : ℕ) : (M.row c d j).Commutes :=
  fun f g i k x => (M.forward f).graded_square c (M.forward i) (M.forward g)
    (M.forward k) (M.squares f g i k) d j x

theorem quotient_commutes : (M.quotient c d).Commutes :=
  fun f g i k x => (M.forward f).top_square c (M.forward i) (M.forward g)
    (M.forward k) (M.squares f g i k) d x

def extend (j : ℕ) : (M.row c d j).Family (M.polynomial c j) :=
  fun u => (complex ((A u).setting c) K).push (Motion.deg ((A u).setting c)) d j

def retract (j : ℕ) : (M.polynomial c j).Family (M.row c d j) :=
  fun u => (complex ((A u).setting c) K).pull (Motion.deg ((A u).setting c)) d j

theorem exact_row (hi : Independent E) (hl : M.Local c E)
    (j : ℕ) (hj : s < j+n) : Acyclic (M.row c d (j+1)) := by
  apply acyclic_summand (F := M.extend c d (j+1)) (G := M.retract c d (j+1))
  · exact fun e x => ((M.forward e).realizes c d _ x).symm
  · exact fun e x => ((M.forward e).retracts c d _ x).symm
  · exact fun _ x => System.recover _ _ _ _ x
  · exact M.contractible c hi hl j hj

def differential (j : ℕ) : (M.row c d j).Family (M.row c d (j+1)) :=
  fun u => (complex ((A u).setting c) K).diff (Motion.deg ((A u).setting c)) d j

def project : (M.row c d (s+1)).Family (M.quotient c d) :=
  fun u => ((A u).setting c).quotient d (standard (A u).V) K

theorem middle (j : ℕ) (hj : j < s) (u : Vertex n) :
    Function.Exact (M.differential c d j u) (M.differential c d (j+1) u) := by
  let H := complex ((A u).setting c) K
  let w := Motion.deg ((A u).setting c)
  have ht : H.Graded w := (A u).grid.grade _ _ _ (A u).ok
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := H.below w d ht j hj x hx
    exact ⟨y,hy.symm⟩
  · rintro ⟨y,rfl⟩
    exact (H.finiteComplex w d ht).dd j y

def ladder (hi : Independent E) (hl : M.Local c E) : Ladder (M.quotient c d) s where
  bound := hi.bound
  row := M.row c d
  step := M.differential c d
  finish := M.project c d
  sq := M.row_commutes c d
  chain j := fun e x => ((M.forward e).chain c d j x).symm
  end_map := fun e x => (M.forward e).on_class c d x
  below := M.middle c d
  last _ _ := Submodule.Quotient.mk_eq_zero _
  onto u := ((A u).setting c).surj d (standard (A u).V) K
  upper j _ hj := M.exact_row c d hi hl j hj

/-- The entire cube of quotient representations is exact in all
positive degrees, including the two terminal layers. -/
theorem resolved (hi : Independent E) (hl : M.Local c E) :
    Resolved (M.quotient c d) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Resolved]
    exact ⟨(M.ladder c d hi hl).exact,fun b =>
      ih (M.side b) hi.tail_independent (side_local hl b)⟩

end Board
end Forest

end Collisions

end
end CommutingLifts
