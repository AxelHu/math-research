module
public import CommutingLifts.MatroidTestsValuation

/-!
# Exactly which powers give universal divided positivity on forest transversals
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Collisions Cube Equiv HRank

namespace Groups

variable {s n d : ℕ} (T : Groups s n) (A : Graphic s d) (k : ℕ)

/-- A common placement, arbitrary multiplicities and arbitrary
internal diagram orders and shifts. The component names are fixed. -/
def Divides : Prop :=
  ∀ ⦃I U W : Type⦄ [LinearOrder I] [Fintype U] [AddCommGroup W] [Module ℚ W]
    (D : Vertex n → Labelled I) (c : I → Clr s) (ρ : Perm U →* Module.End ℚ W),
    Placed D ρ c T → ∀ m, AfterDivision (Fintype.card U) k (Changes.mixed D c A m)

/-- One prescribed order of the s+1 components, zero shifts, two
letters, and skew rook strips in the common regular representation. -/
def Test (o : OrderCode s) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (R : Vertex n → Rooks s V)
    (h : ∀ u, Function.Surjective (R u).tag), Fintype.card V ≤ s+1+2*(d+n) →
    Placed (fun u => (R u).label o (h u)) (Rooks.regular V ℚ) o.symm T →
    AfterDivision (Fintype.card V) k (Changes.mixed (fun u => (R u).label o (h u)) o.symm A 2)

theorem test_of_divides (o : OrderCode s) (ha : T.Divides A k) : T.Test A k o :=
  by
    intro V _ R h _ H
    exact ha _ _ _ H 2

theorem forced (o : OrderCode s) (hb : T.Test A k o) :
    T.Nullity A k := by
  intro x hx
  obtain ⟨Z⟩ := T.complete A hx
  have hs : Fintype.card (Pieces s Z.Slot) ≤ s+1+2*(d+n) := by
    change Fintype.card (Option (Fin s) ⊕ (Z.Slot × Bool)) ≤ _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_option,Fintype.card_fin]
    have := Z.count
    omega
  have hp := hb ((Z.layout o).strip Z.toggle) ((Z.layout o).onto Z.toggle) hs
    (Z.witness o T hx)
  have he := Z.lower o hp
  have hu := Z.upper o hp
  have hr := T.height_le A hx
  omega

variable {e : ℕ} (Q : Graphic s e) (h : Below A.M Q.M)

include h

theorem suffice (hi : T.Independent Q) (ht : T.Nullity A k) : T.Divides A k := by
  intro I U W _ _ _ _ D c ρ H m
  exact H.divided A Q h hi ht m

/-- For forest transversals take Q to be the full graphic matroid.
There is no prior upper bound on the exponent of the divisor. -/
theorem normal_form (hi : T.Independent Q) :
    T.Divides A k ↔ T.Nullity A k := by
  let o : OrderCode s := Fintype.equivFinOfCardEq (by simp [Clr])
  exact ⟨fun f => T.forced A k o (T.test_of_divides A k o f),T.suffice A k Q h hi⟩

theorem normal_test (hi : T.Independent Q) (o : OrderCode s) :
    T.Test A k o ↔ T.Nullity A k :=
  ⟨T.forced A k o, fun ht => T.test_of_divides A k o (T.suffice A k Q h hi ht)⟩

theorem criterion_gap (hg : T.Gap A Q k) :
    T.Divides A k ↔ T.Independent Q ∧ T.Nullity A k := by
  refine ⟨fun hf => ?_,fun hh => T.suffice A k Q h hh.1 hh.2⟩
  let o : OrderCode s := Fintype.equivFinOfCardEq (by simp [Clr])
  have ht := T.forced A k o (T.test_of_divides A k o hf)
  refine ⟨fun x hx => ?_, ht⟩
  have he := T.count hx
  rw [← Set.coe_ncard_eq_encard] at he
  have hn : (Set.range x).ncard = n := by exact_mod_cast he
  apply (count_height Q x).mp
  rw [hn]
  exact le_antisymm (T.height_le Q hx) ((ht x hx).symm.trans_le (hg x hx))

end Groups

end MatroidTests

end
end CommutingLifts
