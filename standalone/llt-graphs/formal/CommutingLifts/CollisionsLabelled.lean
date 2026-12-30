module
public import CommutingLifts.CollisionsRectFinish

/-!
# Match pieces independently of the orders used to compute the two inversion statistics
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


/-- A tuple with external labels I. Its own order on the pieces T, hence
also the order used in the inversion statistic, is unrestricted. -/
structure Labelled (I : Type u) where
  V : Type u
  C : Type u
  T : Type u
  [ordV : LinearOrder V]
  [ordC : LinearOrder C]
  [ordT : LinearOrder T]
  [finV : Fintype V]
  [finC : Fintype C]
  [finT : Fintype T]
  grid : Grid V C T
  onto : Function.Surjective grid.tag
  name : I ≃ T
  b : ColorTable.Pairs T → ℕ
  ok : ∀ t, b t ≤ grid.minimum t

attribute [instance] Labelled.ordV Labelled.ordC Labelled.ordT
  Labelled.finV Labelled.finC Labelled.finT


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


def setting (c : I → Clr s) : A.grid.Setting s := ⟨c ∘ A.name.symm,A.b,A.ok⟩

abbrev base := A.setting (fun _ => (none : Clr 0))
abbrev fresh := separate A.base

def slot (i : I) := site (A.name i)
abbrev Bin (i : I) := A.grid.Region (A.slot i)

def mark (v : A.V) : I := A.name.symm (A.grid.tag v)

omit [Fintype I] [LinearOrder I] in
theorem site_mark (v : A.V) (i : I) :
    A.slot i (A.grid.tag v) ↔ A.mark v = i := (A.name.symm_apply_eq).symm

/-- Sort a label pair in the tuple's own order. -/
def edge (d : Edge I) : Edge A.T :=
  if h : A.name d.val.1 < A.name d.val.2 then ⟨(A.name d.val.1,A.name d.val.2),h⟩
  else ⟨(A.name d.val.2,A.name d.val.1),
    lt_of_le_of_ne (le_of_not_gt h) (A.name.injective.ne d.property.ne.symm)⟩

omit [Fintype I] in
theorem edge_order (d : Edge I) :
    (A.edge d).val = (A.name d.val.1,A.name d.val.2) ∨
    (A.edge d).val = (A.name d.val.2,A.name d.val.1) := by
  unfold edge
  split <;> simp

omit [Fintype I] in
theorem edge_onto : Function.Surjective A.edge := by
  rintro ⟨⟨x,y⟩,h⟩
  change x < y at h
  obtain ⟨i,rfl⟩ := A.name.surjective x
  obtain ⟨j,rfl⟩ := A.name.surjective y
  rcases lt_or_gt_of_ne (ne_of_apply_ne A.name h.ne) with hij|hji
  · exact ⟨⟨(i,j),hij⟩,by simp [edge,h]⟩
  · exact ⟨⟨(j,i),hji⟩,by simp [edge,h.asymm]⟩

omit [Fintype I] in
theorem pair_labels (d : Edge I) (a : A.T) : pair (A.edge d) a ↔ pair d (A.name.symm a) := by
  simp only [pair,A.name.symm_apply_eq]
  rcases A.edge_order d with h|h <;> simp [h,or_comm]

omit [Fintype I] in
theorem internal (c : I → Clr s) (π : Part s) (d : Edge I) :
    joins A.fresh.c (spread (A.setting c) π) (A.edge d) ↔ joins c π d := by
  change joins (separate (A.setting c)).c _ _ ↔ _
  rw [joins_spread]
  unfold joins
  rcases A.edge_order d with h|h
  · simp [h,setting]
  · simp only [h,setting,Function.comp_apply,Equiv.symm_apply_apply]
    exact ⟨π.symm,π.symm⟩

end Labelled

end Collisions

end
end CommutingLifts
