module
public import CommutingLifts.CommutingLeavesPresented

/-!
# The first adjoint homology as the kernel of the induced bracket
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

open scoped TensorProduct

variable {L T : Type*} [LieRing L] [AddCommGroup T]

/-- Image of the second Chevalley--Eilenberg differential
`L ⊗ Λ² L → L ⊗ L` for the right adjoint action. -/
def boundaries (L : Type*) [LieRing L] : Submodule ℤ (L ⊗[ℤ] L) :=
  Submodule.span ℤ {z | ∃ x y u : L,
    z = ⁅x,y⁆ ⊗ₜ[ℤ] u - ⁅x,u⁆ ⊗ₜ[ℤ] y - x ⊗ₜ[ℤ] ⁅y,u⁆}

abbrev Ordered (L : Type*) [LieRing L] := (L ⊗[ℤ] L) ⧸ boundaries L

def slot (x y : L) : Ordered L := (boundaries L).mkQ (x ⊗ₜ[ℤ] y)

theorem boundary (x y u : L) :
    slot ⁅x,y⁆ u - slot ⁅x,u⁆ y - slot x ⁅y,u⁆ = 0 := by
  unfold slot
  rw [← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x,y,u,rfl⟩

def fromOrdered (f : L →ₗ[ℤ] L →ₗ[ℤ] T)
    (h : ∀ x y u, f ⁅x,y⁆ u - f ⁅x,u⁆ y - f x ⁅y,u⁆ = 0) :
    Ordered L →ₗ[ℤ] T :=
  (boundaries L).liftQ (TensorProduct.lift f) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,u,rfl⟩
    change TensorProduct.lift f (_ - _ - _) = 0
    rw [map_sub, map_sub, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, h])

@[simp] theorem fromOrdered_slot (f : L →ₗ[ℤ] L →ₗ[ℤ] T)
    (h : ∀ x y u, f ⁅x,y⁆ u - f ⁅x,u⁆ y - f x ⁅y,u⁆ = 0) (x y : L) :
    fromOrdered f h (slot x y) = f x y := TensorProduct.lift.tmul x y

def bracket (L : Type*) [LieRing L] : Ordered L →ₗ[ℤ] L :=
  fromOrdered (LinearMap.mk₂ ℤ (fun x y : L => ⁅x,y⁆)
    add_lie (fun _ _ _ => smul_lie _ _ _) lie_add (fun _ _ _ => lie_smul _ _ _)) (by
      intro x y z
      change ⁅⁅x,y⁆,z⁆ - ⁅⁅x,z⁆,y⁆ - ⁅x,⁅y,z⁆⁆ = 0
      rw [leibniz_lie, ← lie_skew y ⁅x,z⁆]
      abel)

@[simp] theorem bracket_slot (x y : L) : bracket L (slot x y) = ⁅x,y⁆ := rfl

/-- Cycles modulo boundaries, taking the quotient before the kernel. -/
abbrev HOne (L : Type*) [LieRing L] := LinearMap.ker (bracket L)

def slotMap (L : Type*) [LieRing L] : L →ₗ[ℤ] L →ₗ[ℤ] Ordered L :=
  (LinearMap.llcomp ℤ L _ _ (boundaries L).mkQ).comp (TensorProduct.mk ℤ L L)

@[simp] theorem slotMap_apply (x y : L) : slotMap L x y = slot x y := rfl

@[simp] theorem slot_neg (x y : L) : slot (-x) y = -slot x y := by
  simp [slot, TensorProduct.neg_tmul]

/-- The polarized diagonal is invariant in the quotient by adjoint boundaries. -/
theorem slot_invariant (x y z : L) :
    slot ⁅x,y⁆ z + slot z ⁅x,y⁆ = slot x ⁅y,z⁆ + slot ⁅y,z⁆ x := by
  have h := boundary z x y
  rw [← lie_skew z x, ← lie_skew z y, slot_neg, slot_neg] at h
  have e := sub_eq_zero.mp (boundary x y z)
  rw [← sub_eq_zero.mp h, ← e]
  abel

def toOrdered (L : Type*) [LieRing L] : Killing L →ₗ[ℤ] Ordered L :=
  fromPairing (slotMap L + (slotMap L).flip) (fun x y => add_comm (slot x y) (slot y x))
    (fun x y z => slot_invariant x y z)

@[simp] theorem toOrdered_pair (x y : L) :
    toOrdered L (pair x y) = slot x y + slot y x := rfl

def toAdjoint (L : Type*) [LieRing L] : Killing L →ₗ[ℤ] HOne L :=
  (toOrdered L).codRestrict (HOne L) (by
    intro v
    obtain ⟨q,rfl⟩ := (killingRelations L).mkQ_surjective v
    induction q using TensorProduct.inductionOn with
    | tmul x y =>
      change bracket L (toOrdered L (pair x y)) = 0
      rw [toOrdered_pair, map_add, bracket_slot, bracket_slot, ← lie_skew x y, neg_add_cancel]
    | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb)

@[simp] theorem toAdjoint_coe (v : Killing L) :
    (toAdjoint L v).val = toOrdered L v := rfl

end CommutingLeaves

end
end CommutingLifts
