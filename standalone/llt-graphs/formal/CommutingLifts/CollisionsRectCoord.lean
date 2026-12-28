module
public import CommutingLifts.CollisionsRectPlain

/-!
# Rectangles characterized solely by the occupied integral coordinates of a grid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset MvPolynomial
open scoped Classical

namespace Rect
open Split Bridge Motion

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ} {n : ℕ}
    {i : T}

attribute [local instance high] regionEq


/-- A translated, axis-aligned rectangle in the original grid.
No assumption on a Schur function or on multiplicities occurs here. -/
structure Piece (g : Grid V C T) (i : T) where
  height : ℕ
  width : ℕ
  positive : 0 < width
  x : ℤ
  y : ℤ
  pos : Cell height width ≃ g.Region (site i)
  col (u : Cell height width) : g.x (g.col (pos u).val) = x + u.2.val
  row (u : Cell height width) : g.row (pos u).val = y + u.1.val

omit [Fintype V] [Fintype C] [Fintype T] in
theorem same_column {u v : g.Region (site i)} (h : g.x (g.col u.val) = g.x (g.col v.val)) :
    g.col u.val = g.col v.val := by
  have he : g.diag (g.col u.val) = g.diag (g.col v.val) :=
    (show g.tag u.val = i from u.property).trans (show g.tag v.val = i from v.property).symm
  rcases lt_trichotomy (g.col u.val) (g.col v.val) with hlt|e|hgt
  · exact ((g.bounds _ _ hlt he).1.ne h.symm).elim
  · exact e
  · exact ((g.bounds _ _ hgt he.symm).1.ne h).elim

/-- Closed-open coordinate bounds, with no missing lattice sites. -/
def IsRectangle (g : Grid V C T) (i : T) :=
  ∃ (x y : ℤ) (b c : ℕ), 0 < c ∧
    ∀ X Y : ℤ, (∃ u : g.Region (site i), g.x (g.col u.val) = X ∧ g.row u.val = Y) ↔
      (x ≤ X ∧ X < x + c ∧ y ≤ Y ∧ Y < y + b)

omit [Fintype V] [Fintype C] [Fintype T] in
theorem realize (h : IsRectangle g i) : Nonempty (Piece g i) := by
  obtain ⟨x,y,b,c,hc,he⟩ := h
  have ht (z : Cell b c) : ∃ v : g.Region (site i), g.x (g.col v.val) = x + z.2.val ∧
      g.row v.val = y + z.1.val := (he _ _).mpr (by omega)
  choose f hf using ht
  have hi : Function.Injective f := by
    intro u v hu
    have h1 := hf u
    rw [hu] at h1
    have h2 := hf v
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hs : Function.Surjective f := by
    intro u
    let X := g.x (g.col u.val)
    let Y := g.row u.val
    have hh := (he X Y).mp ⟨u,rfl,rfl⟩
    let a : Fin b := ⟨(Y-y).toNat,by omega⟩
    let d : Fin c := ⟨(X-x).toNat,by omega⟩
    let z : Cell b c := (a,d)
    have hx : g.x (g.col (f z).val) = X := (hf z).1.trans (by dsimp [z,d]; omega)
    have hy : g.row (f z).val = Y := (hf z).2.trans (by dsimp [z,a]; omega)
    exact ⟨z,Subtype.ext (g.unique (same_column hx) (congrArg₂ (· - ·) hx hy))⟩
  exact ⟨b,c,hc,x,y,Equiv.ofBijective f ⟨hi,hs⟩,fun z => (hf z).1,fun z => (hf z).2⟩

end Rect

end Collisions

end
end CommutingLifts
