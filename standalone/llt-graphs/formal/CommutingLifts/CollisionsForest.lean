module
public import CommutingLifts.CollisionsMixedScore
public import CommutingLifts.CumulantsMobiusBlocks

/-!
# Forests as lists of color pairs with full graphic rank
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Restrictions Cumulants.ChainWeight
open Finset
open scoped Classical
namespace Forest
variable {s n t m : ℕ}


abbrev Edges (s n : ℕ) := Fin n → Clr s × Clr s

def Inside (E : Edges s n) (π : Part s) := ∀ i, π (E i).1 (E i).2

/-- Graphic independence in partition form. The number of links plus
the number of components (isolates included) is the number of vertices.
Only the upper bound needs to be imposed. -/
def Independent (E : Edges s n) := ∀ π, Inside E π → blocks π + n ≤ s + 1

def tail (E : Edges s (n+1)) : Edges s n := fun i => E i.succ
def moveAlong (E : Edges s n) (f : Clr s → Clr t) : Edges t n :=
  fun i => (f (E i).1,f (E i).2)

@[instance_reducible] def glue (π : Part s) (a b : Clr s) : Part s :=
  Setoid.ker fun i => if π i a then key π b else key π i

theorem self_glue (π : Part s) (a b : Clr s) : glue π a b a b := by
  rw [glue,Setoid.ker_def,ite_eq_left (π.refl a),ite_self]

theorem refine_glue (π : Part s) (a b : Clr s) : π ≤ glue π a b := by
  intro i j h
  rw [glue,Setoid.ker_def,propext (show π i a ↔ π j a from
    ⟨π.trans (π.symm h),π.trans h⟩),key_eq.mpr h]

theorem glue_count (π : Part s) (a b : Clr s) :
    blocks π ≤ blocks (glue π a b) + 1 := by
  let f : Quotient π → Quotient (glue π a b) :=
    Quotient.map id fun _ _ h => refine_glue π a b h
  let g (u : Quotient π) := if u = key π a then none else some (f u)
  have hg : Function.Injective g := by
    intro u v
    obtain ⟨i,rfl⟩ := Quotient.mk_surjective u
    obtain ⟨j,rfl⟩ := Quotient.mk_surjective v
    change g (key π i) = g (key π j) → _
    unfold g
    split_ifs with hi hj hj
    · exact fun _ => hi.trans hj.symm
    · exact nofun
    · exact nofun
    intro he
    have hh : glue π a b i j := Quotient.exact (Option.some.inj he)
    rw [glue,Setoid.ker_def,ite_eq_right (mt key_eq.mpr hi),ite_eq_right (mt key_eq.mpr hj)] at hh
    exact hh
  simpa only [blocks,Fintype.card_option] using Fintype.card_le_of_injective g hg

theorem bot_blocks : blocks (⊥ : Part s) = s+1 := by
  have h : Function.Bijective (key (⊥ : Part s)) :=
    ⟨fun _ _ h => key_eq.mp h,Quotient.mk_surjective⟩
  unfold blocks
  rw [← Fintype.card_congr (Equiv.ofBijective _ h),Fintype.card_option,Fintype.card_fin]

theorem Independent.bound {E : Edges s n} (h : Independent E) : n ≤ s := by
  have ht := h ⊤ fun _ => trivial
  rw [one_block] at ht
  omega

theorem Independent.tail_independent {E : Edges s (n+1)} (h : Independent E) :
    Independent (tail E) := by
  intro π hp
  have he : Inside E (glue π (E 0).1 (E 0).2) := by
    intro i
    cases i using Fin.cases with
    | zero => exact self_glue _ _ _
    | succ j => exact refine_glue _ _ _ (hp j)
  have := h _ he
  have := glue_count π (E 0).1 (E 0).2
  omega

end Forest

end Collisions

end
end CommutingLifts
