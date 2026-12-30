module
public import CommutingLifts.BicumulantsCover

/-!
# Restriction to two sets of colors meeting at an anchor
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Restrictions

/-- The non-distinguished colors are the disjoint sum of the two axes. -/
structure Wedge (h v s : ℕ) where
  equiv : Fin h ⊕ Fin v ≃ Fin s

open ChainWeight
attribute [local instance] ChainWeight.partType

namespace Wedge
variable {h v s : ℕ} (D : Wedge h v s)

def col : Clr h → Clr s := Option.map (fun i => D.equiv (.inl i))
def row : Clr v → Clr s := Option.map (fun j => D.equiv (.inr j))

theorem covers (i : Clr s) : (∃ j, D.col j = i) ∨ ∃ j, D.row j = i := by
  cases i with
  | none => exact .inl ⟨none,rfl⟩
  | some i =>
    obtain ⟨a,rfl⟩ := D.equiv.surjective i
    cases a with
    | inl i => exact .inl ⟨some i,rfl⟩
    | inr j => exact .inr ⟨some j,rfl⟩

def left : Clr s → Clr h := fun i =>
  i.bind fun k => (D.equiv.symm k).getLeft?

def right : Clr s → Clr v := fun i =>
  i.bind fun k => (D.equiv.symm k).getRight?

def split (p : Part s) : Part h × Part v :=
  (Setoid.comap D.col p, Setoid.comap D.row p)

theorem mono : Monotone D.split := by
  intro p q hpq
  exact ⟨fun _ _ h => hpq h, fun _ _ h => hpq h⟩

theorem connected (p : Part s) : D.split p = ⊤ ↔ p = ⊤ := by
  constructor
  · intro H
    have hc := Setoid.eq_top_iff.mp (congrArg Prod.fst H)
    have hr := Setoid.eq_top_iff.mp (congrArg Prod.snd H)
    have hi (i) : p i (D.col none) := by
      rcases D.covers i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact hc j none
      · exact hr j none
    exact Setoid.eq_top_iff.mpr fun i j => p.trans (hi i) (p.symm (hi j))
  · rintro rfl
    simp only [split,Setoid.comap_top]
    rfl

@[instance_reducible] def glue (p : Part h × Part v) : Part s := sInf {a | p ≤ D.split a}

theorem adjoint (p : Part h × Part v) (a : Part s) :
    D.glue p ≤ a ↔ p ≤ D.split a := by
  constructor
  · intro h
    refine le_trans ?_ (D.mono h)
    exact ⟨fun _ _ h b hb => hb.1 h, fun _ _ h b hb => hb.2 h⟩
  · exact fun h => sInf_le (show a ∈ {b | p ≤ D.split b} from h)

@[instance_reducible] def restore (p : Part h × Part v) : Part s :=
  Setoid.comap D.left p.1 ⊓ Setoid.comap D.right p.2

@[simp] theorem restore_split (p : Part h × Part v) : D.split (D.restore p) = p := by
  have h₁ (i) : D.left (D.col i) = i := by cases i <;> simp [left,col]
  have h₂ (i) : D.left (D.row i) = none := by cases i <;> simp [left,row]
  have h₃ (i) : D.right (D.col i) = none := by cases i <;> simp [right,col]
  have h₄ (i) : D.right (D.row i) = i := by cases i <;> simp [right,row]
  apply Prod.ext
  · apply Setoid.ext
    intro i j
    change p.1 (D.left (D.col i)) (D.left (D.col j)) ∧
      p.2 (D.right (D.col i)) (D.right (D.col j)) ↔ _
    rw [h₁,h₁,h₃,h₃,and_iff_left (p.2.refl _)]
  · apply Setoid.ext
    intro i j
    change p.1 (D.left (D.row i)) (D.left (D.row j)) ∧
      p.2 (D.right (D.row i)) (D.right (D.row j)) ↔ _
    rw [h₂,h₂,h₄,h₄,and_iff_right (p.1.refl _)]

theorem glue_top (p : Part h × Part v) : D.glue p = ⊤ ↔ p = ⊤ := by
  constructor
  · intro H
    have h : D.glue p ≤ D.restore p := (D.adjoint _ _).mpr (D.restore_split p).ge
    rw [H,top_le_iff,← D.connected,restore_split] at h
    exact h
  · rintro rfl
    exact (D.connected _).mp (top_le_iff.mp ((D.adjoint _ _).mp le_rfl))

end Wedge

end Bicumulants

end
end CommutingLifts
