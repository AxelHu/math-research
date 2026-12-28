module
public import CommutingLifts.CumulantsDescent

/-!
# The two HHL attacks and disjoint payment for the arm subtraction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset ColorTable Restrictions Stock
open scoped Classical
variable {T L : Type*} {h : T → ℕ} [LinearOrder L]

variable [LinearOrder T]

/-- Left to right in one row, or from the right column one row higher. -/
def attack (t : Pairs T) (a b : Box h) : Prop :=
  (a.1 = t.val.1 ∧ b.1 = t.val.2 ∧ a.2.val = b.2.val) ∨
  (b.1 = t.val.1 ∧ a.1 = t.val.2 ∧ a.2.val = b.2.val + 1)

abbrev Invs (w : Box h → L) (t : Pairs T) :=
  {p : Box h × Box h // attack t p.1 p.2 ∧ w p.2 < w p.1}

namespace Mask
variable (m : Mask h)

/-- Arm cells directly to the right of a descent, by later column. -/
abbrev Tests (t : Pairs T) :=
  {j : Fin (h t.val.1) // m.up t.val.1 j.val ∧ j.val+1 < h t.val.2}

def arm (t : Pairs T) : ℕ := Fintype.card (m.Tests t)

variable [Fintype T]

theorem original (t : Pairs T) (a b : Box h) :
    m.skew.grid.original t a b ↔ attack t a b := by
  obtain ⟨u,i⟩ := a
  obtain ⟨v,j⟩ := b
  unfold Grid.original
  rw [m.content,m.content]
  change ((u = _ ∧ v = _ ∧ _) ∨ (v = _ ∧ u = _ ∧ _)) ↔
    ((u = _ ∧ v = _ ∧ i.val = j.val) ∨ (v = _ ∧ u = _ ∧ i.val = j.val + 1))
  rw [show -(i.val : ℤ) = -j.val ↔ i.val = j.val by omega,
    show -(j.val : ℤ) = -i.val + 1 ↔ i.val = j.val + 1 by omega]

theorem attacks (w : Box h → L) (t : Pairs T) :
    m.skew.grid.attacks w t = Fintype.card (Invs w t) := by
  unfold Grid.attacks
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  exact { toFun := fun p => ⟨p.val,(m.original _ _ _).mp p.property.1,p.property.2⟩
          invFun := fun p => ⟨p.val,(m.original _ _ _).mpr p.property.1,p.property.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }

omit [Fintype T] in
theorem discharge (w : Box h → L) (hw : desc w = m)
    (t : Pairs T) (j : m.Tests t) :
    ∃ p : Invs w t, p.val.1.2.val = j.val.val + 1 := by
  let a := t.val.1
  let b := t.val.2
  have e := m.bound _ _ j.property.1
  let x := hi a j.val.val e
  let y := lo a j.val.val e
  let z := hi b j.val.val j.property.2
  have he : w y < w x := by
    rw [show w y < w x ↔ (desc w).up a j.val.val from (desc_iff w a j.val.val e).symm,hw]
    exact j.property.1
  by_cases l : w z < w x
  · exact ⟨⟨(x,z),.inl ⟨rfl,rfl,rfl⟩,l⟩,rfl⟩
  · exact ⟨⟨(z,y),.inr ⟨rfl,rfl,rfl⟩,he.trans_le (le_of_not_gt l)⟩,rfl⟩

theorem lower (w : Box h → L) (hw : desc w = m) (t : Pairs T) :
    m.arm t ≤ Fintype.card (Invs w t) := by
  choose f hf using m.discharge w hw t
  refine Fintype.card_le_of_injective f ?_
  intro i j e
  apply Subtype.ext
  apply Fin.ext
  exact Nat.succ.inj ((hf i).symm.trans (e ▸ hf j))

theorem admissible (t : Pairs T) : m.arm t ≤ m.skew.grid.minimum t := by
  let g := m.skew.grid
  have p := m.lower g.level ((m.valid _).mp g.canonical) t
  exact p.trans_eq ((m.attacks g.level t).symm.trans (g.inv_eq g.level t).symm)

variable {s : ℕ}

def setup (c : T → Clr s) : m.skew.grid.Setting s :=
  ⟨c,m.arm,m.admissible⟩

end Mask
end Ribbon

end Cumulants

end
end CommutingLifts
