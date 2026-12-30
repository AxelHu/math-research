module
public import CommutingLifts.CollisionsLabelCarry

/-!
# Restriction of an external matching to any chosen set of pieces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


open Cumulants.Blocks Cumulative
variable (p : I → Prop)


omit [Fintype I]

def active : A.T → Prop := p ∘ A.name.symm

def select : Labelled (Subtype p) where
  V := A.grid.Region (A.active p)
  C := Columns A.grid (A.active p)
  T := Subtype (A.active p)
  grid := part A.grid (A.active p)
  onto := part_onto _ _ A.onto
  name := Equiv.subtypeEquiv A.name (by intro i; simp [active])
  b := (restrict (A.active p) A.base).b
  ok := (restrict (A.active p) A.base).ok

omit [LinearOrder I] in
theorem selected_slot (i : Subtype p) (m : ℕ) :
    (A.select p).base.llt ((A.select p).slot i) m = A.base.llt (A.slot i.val) m :=
  nested_site _ A.base ((A.select p).name i) m

theorem selected_edge (d : Edge (Subtype p)) :
    forget ((A.select p).edge d) = A.edge (forget d) := by
  apply Subtype.ext
  have hh : (A.select p).name d.val.1 < (A.select p).name d.val.2 ↔
      A.name (forget d).val.1 < A.name (forget d).val.2 := Iff.rfl
  by_cases ht : A.name (forget d).val.1 < A.name (forget d).val.2
  · rw [edge,dite_eq_left (hh.mpr ht),edge,dite_eq_left ht]
    rfl
  · rw [edge,dite_eq_right (mt hh.mp ht),edge,dite_eq_right ht]
    rfl

theorem selected_pair (d : Edge (Subtype p)) (m : ℕ) :
    (A.select p).pairValue d m = A.pairValue (forget d) m := by
  change _ = A.base.llt (pair (A.edge (forget d))) m
  rw [← A.selected_edge p d]
  exact nested_pair _ A.base ((A.select p).edge d) m

theorem selected_size (d : Edge (Subtype p)) :
    (A.select p).pairSize d = A.pairSize (forget d) := by
  change _ = Fintype.card (A.grid.Region (pair (A.edge (forget d))))
  rw [← A.selected_edge p d]
  exact Fintype.card_congr (pairSites A.grid (A.active p) ((A.select p).edge d))

omit [LinearOrder I] in
theorem selected_total (m : ℕ) :
    character (A.select p).base ⊤ m = A.base.llt (A.active p) m :=
  local_character _ A.base ⊤ (joined_top _ _) m

omit [LinearOrder I] in
theorem selected_singles (hs : SameSingles A B) : SameSingles (A.select p) (B.select p) := by
  intro i l
  rw [selected_slot,selected_slot,hs]

theorem selected_simple (hm : ∀ d, A.Simple d) (d : Edge (Subtype p)) : (A.select p).Simple d := by
  rw [Simple,selected_size]
  intro a ha
  change ((Alternant.schurCoeff a ((A.select p).pairValue d _)).eval 1) ≤ _
  rw [selected_pair]
  exact hm (forget d) a ha

theorem selected_order (hp : ∀ d, A.Order B d) (d : Edge (Subtype p)) :
    (A.select p).Order (B.select p) d := by
  rw [Order,selected_size]
  intro a ha
  rw [selected_pair,selected_pair]
  exact hp (forget d) a ha

end Labelled

end Collisions

end
end CommutingLifts
