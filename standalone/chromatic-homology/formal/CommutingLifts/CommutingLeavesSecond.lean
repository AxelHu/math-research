module
public import CommutingLifts.CommutingLeavesAdjoint

/-!
# The integral second Chevalley–Eilenberg group in generators and relations
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

open scoped TensorProduct

variable {L T : Type*} [LieRing L] [AddCommGroup T]

def secondRelations (L : Type*) [LieRing L] : Submodule ℤ (L ⊗[ℤ] L) :=
  Submodule.span ℤ {t | (∃ x : L, t = x ⊗ₜ[ℤ] x) ∨ ∃ x y z : L,
    t = ⁅x,y⁆ ⊗ₜ[ℤ] z + ⁅y,z⁆ ⊗ₜ[ℤ] x + ⁅z,x⁆ ⊗ₜ[ℤ] y}

/-- The exterior square modulo the third Chevalley–Eilenberg boundary. -/
abbrev ExteriorQ (L : Type*) [LieRing L] := (L ⊗[ℤ] L) ⧸ secondRelations L

def exteriorMap (L : Type*) [LieRing L] : L →ₗ[ℤ] L →ₗ[ℤ] ExteriorQ L :=
  (LinearMap.llcomp ℤ L _ _ (secondRelations L).mkQ).comp (TensorProduct.mk ℤ L L)

def wedge (x y : L) : ExteriorQ L := exteriorMap L x y

theorem wedge_self (x : L) : wedge x x = 0 := by
  change (secondRelations L).mkQ (x ⊗ₜ[ℤ] x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inl ⟨x,rfl⟩)

theorem skew (x y : L) : wedge y x = -wedge x y := by
  have h := wedge_self (x+y)
  unfold wedge at h
  simp only [map_add, LinearMap.add_apply] at h
  change wedge x x + wedge y x + (wedge x y + wedge y y) = 0 at h
  rw [wedge_self, wedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem wedge_jacobi (x y z : L) :
    wedge ⁅x,y⁆ z + wedge ⁅y,z⁆ x + wedge ⁅z,x⁆ y = 0 := by
  change (secondRelations L).mkQ (⁅x,y⁆ ⊗ₜ[ℤ] z) +
    (secondRelations L).mkQ (⁅y,z⁆ ⊗ₜ[ℤ] x) + (secondRelations L).mkQ (⁅z,x⁆ ⊗ₜ[ℤ] y) = 0
  rw [← map_add, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inr ⟨x,y,z,rfl⟩)

theorem wedge_neg (x y : L) : wedge (-x) y = -wedge x y := by
  simp [wedge]

def fromExterior (f : L →ₗ[ℤ] L →ₗ[ℤ] T) (ha : ∀ x, f x x = 0)
    (hj : ∀ x y z, f ⁅x,y⁆ z + f ⁅y,z⁆ x + f ⁅z,x⁆ y = 0) :
    ExteriorQ L →ₗ[ℤ] T :=
  (secondRelations L).liftQ (TensorProduct.lift f) (by
    refine Submodule.span_le.mpr ?_
    rintro _ (⟨x,rfl⟩ | ⟨x,y,z,rfl⟩)
    · change TensorProduct.lift f (x ⊗ₜ[ℤ] x) = 0
      rw [TensorProduct.lift.tmul, ha]
    · change TensorProduct.lift f (_ + _ + _) = 0
      rw [map_add, map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, hj])

@[simp] theorem fromExterior_wedge (f : L →ₗ[ℤ] L →ₗ[ℤ] T)
    (ha : ∀ x, f x x = 0)
    (hj : ∀ x y z, f ⁅x,y⁆ z + f ⁅y,z⁆ x + f ⁅z,x⁆ y = 0) (x y : L) :
    fromExterior f ha hj (wedge x y) = f x y := TensorProduct.lift.tmul x y

def secondBracket (L : Type*) [LieRing L] : ExteriorQ L →ₗ[ℤ] L :=
  fromExterior (LinearMap.mk₂ ℤ (fun x y : L => ⁅x,y⁆)
    add_lie (fun _ _ _ => smul_lie _ _ _) lie_add (fun _ _ _ => lie_smul _ _ _))
    lie_self (by
      intro x y z
      change ⁅⁅x,y⁆,z⁆ + ⁅⁅y,z⁆,x⁆ + ⁅⁅z,x⁆,y⁆ = 0
      rw [← lie_skew ⁅y,z⁆ x, leibniz_lie, ← lie_skew ⁅z,x⁆ y, ← lie_skew z x,
        lie_neg]
      abel)

@[simp] theorem secondBracket_wedge (x y : L) : secondBracket L (wedge x y) = ⁅x,y⁆ := rfl

abbrev HTwo (L : Type*) [LieRing L] := LinearMap.ker (secondBracket L)

end CommutingLeaves

end
end CommutingLifts
