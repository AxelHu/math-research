module
public import CommutingLifts.CollisionsRowSplit
public import Mathlib.Tactic.Order

/-!
# The two interval intersections are exactly the original attacks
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

variable (H : Horizontal g) (d : Edge T)

namespace Pair


def edge : Edge (Subtype (pair d)) :=
  ⟨(⟨d.val.1,Or.inl rfl⟩,⟨d.val.2,Or.inr rfl⟩),d.property⟩

omit [Fintype V] [Fintype C] [Fintype T] in
theorem only (z : Edge (Subtype (pair d))) : z = edge d := by
  have h : z.val.1.val < z.val.2.val := z.property
  have h' : d.val.1 < d.val.2 := d.property
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change z.val.1.val = d.val.1
    rcases z.val.1.property with h₁|h₁
    · exact h₁
    rcases z.val.2.property with h₂|h₂ <;> order
  change z.val.2.val = d.val.2
  rcases z.val.2.property with h₂|h₂
  · rcases z.val.1.property with h₁|h₁ <;> order
  exact h₂

def pointScore (w : Cell g d → Fin 2) (i k : Cell g d) : ℕ :=
  if g.original d i.val k.val ∧ w k < w i then 1 else 0

theorem count_as_pairs (H : Horizontal g) (D : g.Setting s) (w : Cell g d → Fin 2) :
    D.count w = ∑ i, ∑ k, pointScore d w i k := by
  rw [Grid.Setting.count,sum_eq_single_of_mem (edge d) (mem_univ _)]
  · have ht : Blocks.forget (edge d) = d := rfl
    rw [ht,shift d H D,Nat.sub_zero,Grid.localInv,Fintype.card_subtype,card_filter,
      Fintype.sum_prod_type]
    exact sum_congr (univ_eq _ _) fun _ _ =>
      sum_congr (univ_eq _ _) fun _ _ => rfl
  exact fun z _ hz => (hz (only d z)).elim

variable (w : Cell g d → Fin 2)

section
omit [Fintype V] [Fintype C] [Fintype T]

theorem on_left (i j : Fin (L H d).len) : pointScore d w (left H d i) (left H d j) = 0 := by
  simp [pointScore,Grid.original,left_tag,d.property.ne]

theorem on_right (i j : Fin (R H d).len) : pointScore d w (right H d i) (right H d j) = 0 := by
  simp [pointScore,Grid.original,right_tag,d.property.ne.symm]

theorem front (i : Fin (L H d).len) (j : Fin (R H d).len) :
    pointScore d w (left H d i) (right H d j) =
      if (L H d).start+i.val = (R H d).start+j.val ∧
        w (right H d j) < w (left H d i) then 1 else 0 := by
  have hl : g.ct (left H d i).val = (L H d).start+i.val := (L H d).ct i
  have hr : g.ct (right H d j).val = (R H d).start+j.val := (R H d).ct j
  simp [pointScore,Grid.original,left_tag,right_tag,hl,hr,d.property.ne]

theorem back (j : Fin (R H d).len) (i : Fin (L H d).len) :
    pointScore d w (right H d j) (left H d i) =
      if (R H d).start+j.val = (L H d).start-1+i.val ∧
        w (left H d i) < w (right H d j) then 1 else 0 := by
  have hl : g.ct (left H d i).val = (L H d).start+i.val := (L H d).ct i
  have hr : g.ct (right H d j).val = (R H d).start+j.val := (R H d).ct j
  have he : (L H d).start+i.val = (R H d).start+j.val+1 ↔
      (R H d).start+j.val = (L H d).start-1+i.val := by omega
  simp [pointScore,Grid.original,left_tag,right_tag,hl,hr,d.property.ne,he]

end

theorem two_diagonals (D : g.Setting s) :
    D.count w =
      aligned (L H d).start (R H d).start (w ∘ left H d) (w ∘ right H d) +
      aligned (R H d).start ((L H d).start-1) (w ∘ right H d) (w ∘ left H d) := by
  rw [count_as_pairs d H,decompose H d]
  have he (y : Cell g d) := decompose H d (pointScore d w y)
  simp only [he,on_left,on_right,sum_const_zero,zero_add,add_zero,front,back,
    aligned_sum,Function.comp_apply]

end Pair
end Rows

end Collisions

end
end CommutingLifts
