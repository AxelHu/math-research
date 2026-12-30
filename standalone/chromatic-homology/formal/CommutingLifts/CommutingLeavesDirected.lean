module
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.RingTheory.Kaehler.Basic
public import CommutingLifts.CommutingLeavesResidues

/-!
# Ordered pairs and the universal invariant form over any commutative base
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Current

open scoped TensorProduct

variable (R : Type*) [CommRing R] {L M : Type*} [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

def rel (L : Type*) [LieRing L] [LieAlgebra R L] : Submodule R (L ⊗[R] L) :=
  Submodule.span R {t | ∃ x y z : L, t =
    ⁅x,y⁆ ⊗ₜ[R] z - ⁅x,z⁆ ⊗ₜ[R] y - x ⊗ₜ[R] ⁅y,z⁆}

abbrev D (L : Type*) [LieRing L] [LieAlgebra R L] := (L ⊗[R] L) ⧸ rel R L

def ordered (x y : L) : D R L := (rel R L).mkQ (x ⊗ₜ[R] y)

theorem jac (x y z : L) :
    ordered R ⁅x,y⁆ z - ordered R ⁅x,z⁆ y - ordered R x ⁅y,z⁆ = 0 := by
  unfold ordered
  rw [← map_sub, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x,y,z,rfl⟩

def factorD (f : L ⊗[R] L →ₗ[R] M)
    (h : ∀ x y z : L, f (⁅x,y⁆ ⊗ₜ[R] z) - f (⁅x,z⁆ ⊗ₜ[R] y) - f (x ⊗ₜ[R] ⁅y,z⁆) = 0) :
    D R L →ₗ[R] M :=
  (rel R L).liftQ f (by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,z,rfl⟩
    change f (_ - _ - _) = 0
    rw [map_sub, map_sub, h])

@[simp] theorem factorD_apply (f : L ⊗[R] L →ₗ[R] M) (h) (x y : L) :
    factorD R f h (ordered R x y) = f (x ⊗ₜ[R] y) := rfl

def beta (L : Type*) [LieRing L] [LieAlgebra R L] : D R L →ₗ[R] L :=
  factorD R (TensorProduct.lift (LinearMap.mk₂ R (fun x y : L => ⁅x,y⁆)
    add_lie (fun _ _ _ => smul_lie _ _ _) lie_add (fun _ _ _ => lie_smul _ _ _))) (by
      intro x y z
      change ⁅⁅x,y⁆,z⁆ - ⁅⁅x,z⁆,y⁆ - ⁅x,⁅y,z⁆⁆ = 0
      rw [leibniz_lie, ← lie_skew y ⁅x,z⁆]
      abel)

@[simp] theorem beta_apply (x y : L) : beta R L (ordered R x y) = ⁅x,y⁆ := rfl

abbrev Adjoint (L : Type*) [LieRing L] [LieAlgebra R L] := LinearMap.ker (beta R L)

/-- We do not impose symmetry here. -/
def invRel (L : Type*) [LieRing L] [LieAlgebra R L] : Submodule R (L ⊗[R] L) :=
  Submodule.span R {t | ∃ x y z : L, t = ⁅x,y⁆ ⊗ₜ[R] z - x ⊗ₜ[R] ⁅y,z⁆}

abbrev N (L : Type*) [LieRing L] [LieAlgebra R L] := (L ⊗[R] L) ⧸ invRel R L

def pair (x y : L) : N R L := (invRel R L).mkQ (x ⊗ₜ[R] y)

theorem move (x y z : L) : pair R ⁅x,y⁆ z = pair R x ⁅y,z⁆ := by
  unfold pair
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨x,y,z,rfl⟩

theorem swap (x y z : L) : pair R ⁅x,z⁆ y = -pair R x ⁅y,z⁆ := by
  rw [move, ← lie_skew z y]
  simp only [pair, TensorProduct.tmul_neg, map_neg]

theorem symmetric_derived (x y z : L) : pair R z ⁅x,y⁆ = pair R ⁅x,y⁆ z := by
  rw [← move, ← lie_skew z x, move R x y]
  have e := swap R x y z
  simp only [pair, TensorProduct.neg_tmul, map_neg] at e ⊢
  rw [e, neg_neg]

def factorN (f : L ⊗[R] L →ₗ[R] M)
    (h : ∀ x y z : L, f (⁅x,y⁆ ⊗ₜ[R] z) = f (x ⊗ₜ[R] ⁅y,z⁆)) :
    N R L →ₗ[R] M :=
  (invRel R L).liftQ f (by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,z,rfl⟩
    change f (_ - _) = 0
    rw [map_sub, h, sub_self])

@[simp] theorem factorN_apply (f : L ⊗[R] L →ₗ[R] M) (h) (x y : L) :
    factorN R f h (pair R x y) = f (x ⊗ₜ[R] y) := rfl

end Current

end CommutingLeaves

end
end CommutingLifts
