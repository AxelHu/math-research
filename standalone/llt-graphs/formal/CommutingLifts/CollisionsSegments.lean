module
public import CommutingLifts.CollisionsRowIntervals
public import CommutingLifts.CollisionsRectFinish

/-!
# Rows at their actual contents in a skew tuple
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant Cumulants.Restrictions
open Equiv Finset Polynomial
open scoped Classical
universe u

namespace Rows
open Split Bridge

attribute [local instance high] regionEq

variable {V T : Type u} {C : Type*} [LinearOrder V] [LinearOrder T] [LinearOrder C]
    [Fintype V] [Fintype T] [Fintype C] {g : Grid V C T} {i : T} {s m n a b j : ℕ}


/-- A row in the original skew tuple with its leftmost content. -/
structure Segment (g : Grid V C T) (i : T) where
  len : ℕ
  positive : 0 < len
  start : ℤ
  height : ℤ
  pos : Fin len ≃ g.Region (site i)
  ct (u : Fin len) : g.ct (pos u).val = start + u.val
  row (u : Fin len) : g.row (pos u).val = height

namespace Segment

variable (P : Segment g i)

abbrev box (u : Fin P.len) := (P.pos u).val

omit [Fintype V] [Fintype C] [Fintype T]

theorem tag (u : Fin P.len) : g.tag (P.box u) = i := (P.pos u).property

theorem x (u : Fin P.len) : g.x (g.col (P.box u)) = P.start + P.height + u.val := by
  have he := P.ct u
  rw [Grid.ct,P.row] at he
  unfold box
  omega

theorem covered (v : V) (hv : g.tag v = i) : ∃ u, P.box u = v := by
  obtain ⟨u,hu⟩ := P.pos.surjective ⟨v,hv⟩
  exact ⟨u,congrArg Subtype.val hu⟩

theorem same_height (v : V) (hv : g.tag v = i) : g.row v = P.height := by
  obtain ⟨u,rfl⟩ := P.covered v hv
  exact P.row u

include P in
theorem level_zero (v : V) (hv : g.tag v = i) : g.level v = 0 := by
  obtain ⟨u,hu,he⟩ := g.full (g.col v) _ le_rfl ((g.low v).trans (g.high v))
  have ht : g.tag u = i := by rw [Grid.tag,hu]; exact hv
  rw [Grid.level,← he,P.same_height u ht,P.same_height v hv,sub_self]
  rfl

theorem adjacent (u v : Fin P.len) :
    g.Horiz (P.box u) (P.box v) ↔ v.val = u.val+1 := by
  rw [Grid.Horiz,P.tag,P.tag,P.x,P.x,box,box,P.row,P.row]
  simp only [true_and,and_true]
  omega

def piece : Rect.Piece g i where
  height := 1
  width := P.len
  positive := P.positive
  x := P.start + P.height
  y := P.height
  pos := (Equiv.uniqueProd (Fin P.len) (Fin 1)).trans P.pos
  col u := P.x u.2
  row u := by
    change g.row (P.pos u.2).val = P.height + u.1.val
    rw [P.row,show u.1.val = 0 by omega, Nat.cast_zero,add_zero]

include P in
theorem rectangle : Rect.IsRectangle g i := by
  refine ⟨P.start+P.height,P.height,1,P.len,P.positive,?_⟩
  intro X Y
  constructor
  · rintro ⟨v,rfl,rfl⟩
    obtain ⟨u,rfl⟩ := P.pos.surjective v
    have := P.x u
    unfold box at this
    rw [P.row]
    omega
  intro h
  let u : Fin P.len := ⟨(X-P.start-P.height).toNat,by omega⟩
  refine ⟨P.pos u,?_,?_⟩
  · exact (P.x u).trans (by dsimp [u]; omega)
  rw [P.row]
  omega

end Segment

def Horizontal (g : Grid V C T) := ∀ i, Segment g i

omit [Fintype C] [Fintype T] [Fintype V] in
theorem rectangular (h : Horizontal g) : Rect.Rectangular g := fun i => (h i).rectangle

end Rows

end Collisions

end
end CommutingLifts
