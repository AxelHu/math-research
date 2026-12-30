module
public import CommutingLifts.CollisionsLabelSquares
public import CommutingLifts.CollisionsForestCompress

/-!
# A common system of identifications of all separated pieces along a cube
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


/-- The arrows remove changes. This is a cube of constant maps between
the separated models. Commutativity is checked before every base change. -/
structure Board (A : Vertex n → Labelled I) (K : Type*) [Field K] where
  mat : ∀ {i : Fin n} {x y : Vertex n}, Edge i x y → Matrix (Std (A y).V) (Std (A x).V) K
  forward : ∀ {i : Fin n} {x y : Vertex n} (e : Edge i x y), Flow (A x) (A y) (mat e)
  squares : ∀ {i j : Fin n} {a b c d : Vertex n}
    (u : Edge i a b) (v : Edge j a c) (w : Edge j b d) (z : Edge i c d),
      mat w * mat u = mat z * mat v

namespace Board

variable (M : Board A K)

/-- On separating the endpoints in any partition, an inverse preserves
all the pair conditions retained by that partition. -/
def Local (c : I → Clr s) (E : Edges s n) :=
  ∀ {i : Fin n} {x y : Vertex n} (e : Edge i x y) (π : Part s), ¬π (E i).1 (E i).2 →
    ∃ R : Matrix (Std (A x).V) (Std (A y).V) K, CarriesAt (A y) (A x) R c π ∧ R * M.mat e = 1 ∧ M.mat e * R = 1

theorem recolor (h : M.Local c E) (q : Clr s → Clr t) :
    M.Local (q ∘ c) (moveAlong E q) := by
  intro i x y e π hp
  obtain ⟨R,hR,hl,hr⟩ := h e (Setoid.comap q π) hp
  exact ⟨R,⟨hR.ground,fun d hj => hR.cuts d hj⟩,hl,hr⟩

def side {A : Vertex (n+1) → Labelled I} (M : Board A K) (b : Bool) :
    Board (fun x => A (bit b x)) K where
  mat u := M.mat (.later b u)
  forward u := M.forward (.later b u)
  squares f g k h := M.squares (.later b f) (.later b g) (.later b k) (.later b h)

theorem side_local {A : Vertex (n+1) → Labelled I} {M : Board A K} {E : Edges s (n+1)}
    (h : M.Local c E) (b : Bool) : (M.side b).Local c (tail E) :=
  fun e π hp => h (.later b e) π hp

/-- The action is indexed by a common label set for the boxes. -/
structure Labels (U : Type u) where
  e : ∀ x, U ≃ (A x).V
  act : ∀ {i : Fin n} {x y : Vertex n} (f : Edge i x y) (σ : Perm U),
    M.mat f * action K ((e x).permCongr σ) = action K ((e y).permCongr σ) * M.mat f

end Board
end Forest

end Collisions

end
end CommutingLifts
