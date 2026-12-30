module
public import PriceChain.Affine

@[expose] public section

/-!
# Stable rows for completely arbitrary auxiliary phases

A row is stable when both rectangles are constant in the base point,
also for all scalar multiples of the row. The second direction ranges
over the entire alphabet. This one-sided condition defines a subspace
that recovers two genuine pairings on restriction. No condition on the
third differences of the auxiliary phase enters the construction.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def test (f : Quadruple X → UnitAddCircle) (j : Bool) (x y : X) (z : Quadruple X) :=
  rectangle f (leftSlot x) (rightSlot j y) z

lemma test_add (f : Quadruple X → UnitAddCircle) (j : Bool)
    (x w y : X) (z : Quadruple X) :
    test f j (x+w) y z = test f j x y (leftSlot w + z) + test f j w y z := by
  simp only [test,rectangle,map_add,add_assoc]
  rw [add_left_comm (leftSlot w) (rightSlot j y) z]
  abel

def stableRows (K : Type*) [Field K] [Module K X]
    (f : Quadruple X → UnitAddCircle) : Submodule K X where
  carrier := {x | ∀ (a : K) (j : Bool) (y : X) (z w : Quadruple X),
      test f j (a • x) y z = test f j (a • x) y w}
  zero_mem' := by
    intro a j y z w
    simp [test,rectangle]
  add_mem' := by
    intro x u hx hu a j y z w
    rw [smul_add,test_add,test_add,hx a j y _ (leftSlot (a • u) + w),hu a j y z w]
  smul_mem' := by
    intro a x hx b j y z w
    rw [smul_smul]
    exact hx _ _ _ _ _

variable {f : Quadruple X → UnitAddCircle} {g : Quadruple Y → UnitAddCircle}

lemma joint_rows {ξ : K} (hf : Joint (six ξ) f) : stableRows K f = ⊤ := by
  apply eq_top_iff.mpr
  intro x _ a j y z w
  exact (hf.stable (disjoint_slots ξ j (a • x) y) z).trans
    (hf.stable (disjoint_slots ξ j (a • x) y) w).symm

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def RowPair (K : Type*) [Field K] [Module K X] (f : Quadruple X → UnitAddCircle)
    (c d : Bi (ZMod p) (stableRows K f)) : Prop :=
  ∀ (j : Bool) (x y : stableRows K f) z, test f j x.val y.val z =
    ZMod.toAddCircle ((if j then d else c) x y)

lemma capture_rows (K : Type*) [Field K] [Module K X] [Algebra (ZMod p) K]
    (f : Quadruple X → UnitAddCircle) :
    ∃ c d : Bi (ZMod p) (stableRows K f), RowPair p K f c d := by
  let _ := Module.compHom (stableRows K f) (algebraMap (ZMod p) K)
  let a := leftSlot.comp (stableRows K f).subtype.toAddMonoidHom
  let b (j : Bool) := (rightSlot j).comp (stableRows K f).subtype.toAddMonoidHom
  have hs (j : Bool) (x y : stableRows K f) (z : Quadruple X) :
      rectangle f (a x) (b j y) z = rectangle f (a x) (b j y) 0 := by
    have hx := x.property 1 j y.val z 0
    rw [one_smul] at hx
    exact hx
  obtain ⟨c,hc⟩ := pair_of_stable p a (b false) (hs false)
  obtain ⟨d,hd⟩ := pair_of_stable p a (b true) (hs true)
  refine ⟨c,d,?_⟩
  intro j
  cases j
  · exact hc
  · exact hd

lemma rows_aux (A : Series K E) (x : E × X) :
    x ∈ stableRows K (withAux p A f) ↔ x.2 ∈ stableRows K f := by
  constructor
  · intro hx a j y z w
    have hh := hx a j (0,y) (fun i => (0,z i)) (fun i => (0,w i))
    rw [test,test,rectangle_aux,rectangle_aux,add_right_inj] at hh
    exact hh
  intro hx a j y z w
  rw [test,test,rectangle_aux,rectangle_aux,add_right_inj]
  exact hx a j y.2 (fun i => (z i).2) (fun i => (w i).2)

end
end PhasePrices.Chain
