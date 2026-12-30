module
public import PriceChain.Readouts
public import PriceChain.Shape

@[expose] public section

/-!
# Lower bounds from a phase identity modulo arbitrary local functions

This is the algebraic interface after diagonalization of the alphabet
map. The same linear map acts in all four slots and translations are
unrestricted. The hypotheses on auxiliary phases are expressed directly
as joint locality of their third differences.
-/

namespace PhasePrices.Chain

noncomputable section
open Finset Module Submodule

variable {K E X Y : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

def simultaneous (e : X ≃ₗ[K] Y) : Quadruple X →+ Quadruple Y :=
  AddMonoidHom.mk' (fun x i => e (x i)) (by
    intro x y
    funext i; simp)

lemma simultaneous_at (e : X ≃ₗ[K] Y) (t : Quadruple Y)
    (f : Quadruple X → UnitAddCircle) (g : Quadruple Y → UnitAddCircle)
    (x y : X) (j : Bool) (z : Quadruple X) :
    rectangle (fun w => g (simultaneous e w + t) - f w)
      (leftSlot x) (rightSlot j y) z =
      rectangle g (leftSlot (e x)) (rightSlot j (e y)) (simultaneous e z + t) -
        rectangle f (leftSlot x) (rightSlot j y) z := by
  have ha : simultaneous e (leftSlot x) = leftSlot (e x) := by
    funext i; fin_cases i <;> simp [simultaneous,leftSlot]
  have hb : simultaneous e (rightSlot j y) = rightSlot j (e y) := by
    funext i; cases j <;> fin_cases i <;> simp [simultaneous,rightSlot]
  simp only [rectangle,map_add,ha,hb,add_assoc]
  abel

lemma simultaneous_rectangle (e : X ≃ₗ[K] Y) (t : Quadruple Y)
    (f : Quadruple X → UnitAddCircle) (g : Quadruple Y → UnitAddCircle)
    (x y : X) (j : Bool) :
    rectangle (fun w => g (simultaneous e w + t) - f w)
      (leftSlot x) (rightSlot j y) 0 =
      rectangle g (leftSlot (e x)) (rightSlot j (e y)) t -
        rectangle f (leftSlot x) (rightSlot j y) 0 := by
  rw [simultaneous_at,map_zero,zero_add]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def AffineMatch (ξ : K) (A B : Series K E)
    (f : Quadruple X → UnitAddCircle) (g : Quadruple Y → UnitAddCircle) : Prop :=
  ∃ (e : (E × X) ≃ₗ[K] (E × Y)) (t : Quadruple (E × Y)),
    Polar.Local (six ξ)
      (fun w => withAux p B g (simultaneous e w + t) - withAux p A f w)

variable {p} {ξ : K} {A B : Series K E}
    {f : Quadruple X → UnitAddCircle} {g : Quadruple Y → UnitAddCircle}

theorem AffineMatch.observations {c d : Bi (ZMod p) X} {r s : Bi (ZMod p) Y}
    (h : AffineMatch p ξ A B f g) (hf : Captured p f c d) (hg : Captured p g r s) :
    TraceMatch A B c d r s := by
  obtain ⟨e,t,he⟩ := h
  have eq (x y : E × X) (j : Bool) :
      observed (B (if j then 1 else 0)) (if j then s else r) (e x) (e y) =
        observed (A (if j then 1 else 0)) (if j then d else c) x y := by
    have h0 := local_rectangle he (disjoint_slots ξ j x y) 0
    rw [simultaneous_rectangle,hg.test,hf.test] at h0
    exact ZMod.toAddCircle_injective p (sub_eq_zero.mp h0)
  exact ⟨e,fun x y => eq x y false,fun x y => eq x y true⟩

variable [Fintype K] [DecidableEq K] [FiniteDimensional K X] [FiniteDimensional K Y]
    {n : ℕ}

theorem affine_fixed [CharP K 2] (hf : Joint (six ξ) f)
    (h : AffineMatch p ξ (base K n) (twist K n) f f) :
    n * (n-1) / 2 ≤ finrank K X := by
  obtain ⟨c,d,hc⟩ := capture p hf
  exact trace_fixed (h.observations hc hc)

theorem affine_moving [CharP K 2] (hf : Joint (six ξ) f) (hg : Joint (six ξ) g)
    (h : AffineMatch p ξ (base K n) (twist K n) f g) :
    n-1 ≤ finrank K X ∧ n-1 ≤ finrank K Y := by
  obtain ⟨c,d,hc⟩ := capture p hf
  obtain ⟨r,s,hr⟩ := capture p hg
  exact trace_moving (h.observations hc hr)

theorem affine_nonsquare_fixed {ν : K} (hn : 0 < n) (hv : ¬ IsSquare ν)
    (hf : Joint (six ξ) f) :
    ¬ AffineMatch p ξ (base K n) (ν • base K n) f f := by
  obtain ⟨c,d,hc⟩ := capture p hf
  exact fun h => trace_nonsquare_fixed hn hv (h.observations hc hc)

theorem affine_nonsquare_moving {ν : K} (hn : 0 < n) (hv : ¬ IsSquare ν)
    (hf : Joint (six ξ) f) (hg : Joint (six ξ) g)
    (h : AffineMatch p ξ (base K n) (ν • base K n) f g) :
    n ≤ finrank K X ∧ n ≤ finrank K Y := by
  obtain ⟨c,d,hc⟩ := capture p hf
  obtain ⟨r,s,hr⟩ := capture p hg
  exact trace_nonsquare_moving hn hv (h.observations hc hr)

end
end PhasePrices.Chain
