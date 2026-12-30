module
public import CommutingLifts.BlowdownPair
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Flags in the two incidences
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Blowdown

variable {L : Type*} [Lattice L] [IsModularLattice L]
  {z w : L ≃o L} {U P V : L}

omit [IsModularLattice L] in
lemma invariant_image (h : w U ≤ U) (hw : Function.Commute z w) :
    w (z U) ≤ z U := by
  rw [← hw]
  exact z.monotone h

/-- The interval of invariant intermediate lattices encodes the submodules
of the finite flag module. The order is the order before taking quotients. -/
abbrev Section (w : L ≃o L) (P U : L) := {V : L // P ≤ V ∧ V ≤ U ∧ w V ≤ V}

lemma inf_raise_eq (h : P ≤ U) (e : U ⊓ z U ≤ P) :
    (P ⊔ z U) ⊓ U = P := by
  rw [sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.mpr e]

lemma sup_lower_eq (h : z U ≤ V) (e : V ≤ U ⊔ z U) :
    V ⊓ U ⊔ z U = V := by
  rw [inf_sup_assoc_of_le _ h, inf_eq_left.mpr e]

/-- Modular transposition restricted to w-invariant subobjects.
This identifies all flags at an unstable lattice simultaneously. -/
def flagSection (z w : L ≃o L) (U : L) (hw : Function.Commute z w)
    (h : w U ≤ U) :
    Section w (z (lower z U)) U ≃o Section w (z U) (raise z U) where
  toFun x := ⟨x.1 ⊔ z U, le_sup_right, sup_le_sup x.2.2.1 le_rfl,
    by
      rw [w.map_sup]
      exact sup_le_sup x.2.2.2 (invariant_image h hw)⟩
  invFun y := ⟨y.1 ⊓ U, by rw [lower_map, inf_comm]; exact inf_le_inf y.2.1 le_rfl,
    inf_le_right, by rw [w.map_inf]; exact inf_le_inf y.2.2.2 h⟩
  left_inv x := by
    apply Subtype.ext
    apply inf_raise_eq x.2.2.1
    rw [← lower_map]
    exact x.2.1
  right_inv y := Subtype.ext (sup_lower_eq y.2.1 y.2.2.1)
  map_rel_iff' := by
    intro x y
    change x.1 ⊔ z U ≤ y.1 ⊔ z U ↔ x.1 ≤ y.1
    have a := (lower_map z U).ge.trans x.2.1
    have b := (lower_map z U).ge.trans y.2.1
    constructor
    · intro e
      calc
        x.1 = (x.1 ⊔ z U) ⊓ U := (inf_raise_eq x.2.2.1 a).symm
        _ ≤ (y.1 ⊔ z U) ⊓ U := inf_le_inf e le_rfl
        _ = y.1 := inf_raise_eq y.2.2.1 b
    · exact fun e => sup_le_sup e le_rfl

/- Specialization of the two commuting transformations to the
submodule lattice of an arbitrary vector space, finite or infinite. -/
section Modules
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

theorem induced_commute (Z W : E ≃ₗ[K] E) (hw : Function.Commute Z W) :
    Function.Commute (Submodule.orderIsoMapComap Z) (Submodule.orderIsoMapComap W) := by
  intro M
  change (M.map (W : E →ₗ[K] E)).map (Z : E →ₗ[K] E) =
    (M.map (Z : E →ₗ[K] E)).map (W : E →ₗ[K] E)
  ext v
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Z x, ⟨x, hx, rfl⟩, (hw x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨W x, ⟨x, hx, rfl⟩, hw x⟩
end Modules

end Blowdown

end
end CommutingLifts
