module
public import CommutingLifts.CollisionsForestBoard

/-!
# An invertible direction may depend on the chain, even inside the same row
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


def localBox (π : Part s) : Box K n where
  V u := Motion.Tab (A u).grid → Pol K s
  edge e := (M.forward e).partMap c π

def polynomial (j : ℕ) : Box K n where
  V u := (complex ((A u).setting c) K).diagram.Vec j
  edge e := (M.forward e).cochain c j

theorem local_commutes (π : Part s) : (M.localBox c π).Commutes :=
  fun f g i k x => (M.forward f).part_square c (M.forward i) (M.forward g)
    (M.forward k) (M.squares f g i k) π x

def atChain {j : ℕ} (l : Chains.Cell (Part s) j) :
    (M.polynomial c j).Family (M.localBox c (l.val.headD ⊤)) :=
  fun _ => LinearMap.pi fun i => LinearMap.proj ⟨l,i⟩

theorem at_compatible {j : ℕ} (l : Chains.Cell (Part s) j) :
    Box.Compatible (M.atChain c l) := fun _ _ => rfl

theorem collect (j : ℕ) : Function.Bijective
    (fun x : (M.polynomial c j).All =>
      fun l : Chains.Cell (Part s) j => Box.pointwise (M.atChain c l) x) := by
  constructor
  · intro x y he
    funext u z
    exact congrFun (congrFun (congrFun he z.1) u) z.2
  · intro y
    exact ⟨fun u z => y z.1 u z.2,rfl⟩

theorem contractible (hi : Independent E) (hl : M.Local c E)
    (j : ℕ) (hj : s < j+n) : Acyclic (M.polynomial c (j+1)) := by
  apply acyclic_product _ (M.at_compatible c) (M.collect c (j+1))
  intro l
  obtain ⟨i,he⟩ := exposed hi l hj
  apply acyclic_of_direction (M.local_commutes c _) i
  intro a b e
  obtain ⟨R,hR,hl,hr⟩ := hl e _ he
  exact (M.forward e).part_bijective c _ hR hl hr

end Board
end Forest

end Collisions

end
end CommutingLifts
