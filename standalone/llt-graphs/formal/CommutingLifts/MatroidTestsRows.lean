module
public import CommutingLifts.MatroidTestsExpose
public import CommutingLifts.MatroidTestsMoveTop

/-!
# Locality for arbitrary groups of pair changes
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

/-- Once all the potential changes in direction i are separated,
undoing direction i must admit an inverse on that partition. -/
def Local (T : Groups s n) : Prop :=
  ∀ {i : Fin n} {x y : Vertex n} (e : Cube.Edge i x y) (π : Part s),
    Disjoint (T.group i) (edges π) →
      ∃ R : Matrix (Std (A x).V) (Std (A y).V) K,
        CarriesAt (A y) (A x) R c π ∧ R * M.mat e = 1 ∧ M.mat e * R = 1

theorem side_local {A : Vertex (n+1) → Labelled I} {M : Board A K} {T : Groups s (n+1)}
    (hl : Local M c T) (b : Bool) : Local (M.side b) c T.tail :=
  fun e π hp => hl (.later b e) π hp

def localBox (π : Part s) : Box K n where
  V u := Tab (A u).grid → Pol K d
  edge e := Move.partMap S c (M.forward e) π

def polynomial (j : ℕ) : Box K n where
  V u := (B.family.diagram S (complex ((A u).setting c) K)).Vec j
  edge e := Move.cochain S c B.family (M.forward e) j

theorem local_commutes (π : Part s) : (localBox M c S π).Commutes :=
  fun f g i k x => Move.part_square S c (M.forward f) (M.forward i) (M.forward g)
    (M.forward k) (M.squares f g i k) π x

def atChain {j : ℕ} (l : Chains.Cell B.Node j) :
    (polynomial M c S B j).Family (localBox M c S (B.family.label (l.val.headD ⊤))) :=
  fun _ => LinearMap.pi fun i => LinearMap.proj ⟨l,i⟩

theorem at_compatible {j : ℕ} (l : Chains.Cell B.Node j) :
    Box.Compatible (atChain M c S B l) := fun _ _ => rfl

theorem collect (j : ℕ) : Function.Bijective
    (fun x : (polynomial M c S B j).All =>
      fun l : Chains.Cell B.Node j => Box.pointwise (atChain M c S B l) x) := by
  constructor
  · intro x y he
    funext u z
    exact congrFun (congrFun (congrFun he z.1) u) z.2
  · intro y
    exact ⟨fun u z => y z.1 u z.2,rfl⟩

theorem contractible (hi : T.Lower B h) (hl : Local M c T)
    (j : ℕ) (hj : d < j+h) : Acyclic (polynomial M c S B (j+1)) := by
  apply acyclic_product _ (at_compatible M c S B) (collect M c S B (j+1))
  intro l
  obtain ⟨i,he⟩ := T.exposed B hi l hj
  apply acyclic_of_direction (local_commutes M c S _) i
  intro a b e
  obtain ⟨R,hR,hl,hr⟩ := hl e _ he
  exact Move.part_bijective S c (M.forward e) _ hR hl hr

end Changes

end MatroidTests

end
end CommutingLifts
