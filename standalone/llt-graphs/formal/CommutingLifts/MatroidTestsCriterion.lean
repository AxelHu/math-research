module
public import CommutingLifts.MatroidTestsRookObstruction
public import CommutingLifts.MatroidTestsSimpleCube

/-!
# A two-letter characterization of universal grouped mixed positivity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Collisions Cube Equiv

namespace Groups

variable {s n d : ℕ} (T : Groups s n) (A : Graphic s d)

/-- A common placement, arbitrary multiplicities and arbitrary
internal diagram orders and shifts. The component names are fixed. -/
def Universal : Prop :=
  ∀ ⦃I U W : Type⦄ [LinearOrder I] [Fintype U] [AddCommGroup W] [Module ℚ W]
    (D : Vertex n → Labelled I) (c : I → Clr s) (ρ : Perm U →* Module.End ℚ W),
    Placed D ρ c T → ∀ m, Positive (Fintype.card U) (Changes.mixed D c A m)

/-- One prescribed order of the s+1 components, zero shifts, two
letters, and skew rook strips in the common regular representation. -/
def Binary (o : OrderCode s) : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (R : Vertex n → Rooks s V)
    (h : ∀ u, Function.Surjective (R u).tag), Fintype.card V ≤ s+1+2*(d+n) →
    Placed (fun u => (R u).label o (h u)) (Rooks.regular V ℚ) o.symm T →
    Positive (Fintype.card V) (Changes.mixed (fun u => (R u).label o (h u)) o.symm A 2)

theorem binary_of_all (o : OrderCode s) (ha : T.Universal A) : T.Binary A o :=
  by
    intro V _ R h _ H
    exact ha _ _ _ H 2

theorem independent_of_binary (o : OrderCode s) (hb : T.Binary A o) :
    T.Independent A := by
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
  apply (count_height A x).mp
  have hcard : (Set.range x).ncard = n := by
    have he := T.count hx
    rw [← Set.coe_ncard_eq_encard] at he
    exact_mod_cast he
  rw [hcard]
  exact le_antisymm (T.height_le A hx) (le_of_not_gt fun h => Z.negative o h _ hp)

theorem universal (hi : T.Independent A) : T.Universal A := by
  intro I U W _ _ _ _ D c ρ H m
  exact H.positive A hi m

theorem test (o : OrderCode s) : T.Binary A o ↔ T.Independent A :=
  ⟨T.independent_of_binary A o, fun h => T.binary_of_all A o (T.universal A h)⟩

/-- All grouped mixed differences are Schur positive on all actual
placed tuples if and only if every transversal is independent. -/
theorem criterion : T.Universal A ↔ T.Independent A := by
  let o : OrderCode s := Fintype.equivFinOfCardEq (by simp [Clr])
  exact ⟨fun h => (T.test A o).mp (T.binary_of_all A o h),T.universal A⟩

end Groups

end MatroidTests

end
end CommutingLifts
