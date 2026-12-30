module
public import CommutingLifts.MatroidTestsMixed
public import CommutingLifts.CollisionsPlacementComparison

/-!
# The criterion for actual placed filtration spaces, with arbitrary multiplicities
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

variable {U I : Type u} [Fintype U] [LinearOrder I] {K W : Type*}
    [Field K] [AddCommGroup W] [Module K W]
    {ρ : Perm U →* Module.End K W} {s n d m : ℕ}
    {A : Vertex n → Labelled I} {c : I → Clr s} {T : Groups s n}


def Affected (c : I → Clr s) (T : Groups s n) (i : Fin n) (e : Bridge.Edge I) : Prop :=
  s(c e.val.1,c e.val.2) ∈ T.group i

theorem outside {π : Part s} {i : Fin n} {e : Bridge.Edge I}
    (ht : Disjoint (T.group i) (edges π)) (hj : Bridge.joins c π e) :
    ¬Affected c T i e := by
  intro he
  have hn := (edge_mem ⊤ _ _).mp (T.within i he)
  exact Set.disjoint_left.mp ht he ((edge_mem π _ _).mpr ⟨hn.1,hj⟩)

/-- Only placed subspaces are compared. Multiplicities are arbitrary.
There are no arrows or commutativity or invertibility conditions in the data. -/
structure Placed (A : Vertex n → Labelled I) (ρ : Perm U →* Module.End K W)
    (c : I → Clr s) (T : Groups s n) where
  P : ∀ x, (A x).Placement ρ
  later : ∀ {i x y}, Cube.Edge i x y → ∀ d j, (P x).level d j ≤ (P y).level d j
  fixed : ∀ {i x y}, Cube.Edge i x y → ∀ d, ¬Affected c T i d →
    ∀ j, (P y).level d j ≤ (P x).level d j

namespace Placed
variable [CharZero K] (H : Placed A ρ c T)

def base (x : Vertex n) := (H.P x).extend (H.P (initial n))

def between (x y : Vertex n) := (H.base x).trans (H.base y).symm

theorem path (x y z : Vertex n) :
    (H.between y z).M * (H.between x y).M = (H.between x z).M := by
  change ((H.base z).N * (H.base y).M) * ((H.base y).N * (H.base x).M) = _
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (H.base y).M,(H.base y).right,Matrix.one_mul]
  rfl

def board : Board A K where
  mat {_ x y} _ := (H.between x y).M
  forward {_ x y} e := (H.between x y).flow (H.later e)
  squares {_ _ a b z d} _ _ _ _ := (H.path a b d).trans (H.path a z d).symm

theorem locality : Changes.Local H.board c T := by
  intro i x y f π ht
  let L := H.between x y
  exact ⟨L.N,L.symm.atBlocks c π (fun d hd => H.fixed f d (outside ht hd)),L.left,L.right⟩

def labels : H.board.Labels U where
  e x := (H.P x).e
  act {_ x y} _ := (H.between x y).acts


variable (B C : Graphic s d)

include H in
theorem positive (hi : T.Independent B) (m : ℕ) :
    Positive (Fintype.card U) (Changes.mixed A c B m) :=
  Changes.positive c B H.labels hi H.locality m

include H in
theorem compare (hw : ∀ J, C.M.IsBase J → B.M.IsBase J)
    (hi : T.Independent C) (m : ℕ) :
    Positive (Fintype.card U) (Changes.mixed A c B m - Changes.mixed A c C m) :=
  Changes.comparison c B C H.labels hw hi H.locality m

end Placed

end MatroidTests

end
end CommutingLifts
