module
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.Abel

/-!
# Partially commutative Lie rings and the integral Killing module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

open scoped TensorProduct

variable {ι : Type*} {L : Type*} [LieRing L]

def relations (R : ι → ι → Prop) : LieIdeal ℤ (FreeLieAlgebra ℤ ι) :=
  LieSubmodule.lieSpan ℤ (FreeLieAlgebra ℤ ι)
    {y | ∃ i j, R i j ∧ y = ⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆}

/-- The edges in `R` specify which pairs commute. -/
abbrev Presented (R : ι → ι → Prop) := (FreeLieAlgebra ℤ ι) ⧸ relations R

def letter (R : ι → ι → Prop) (i : ι) : Presented R :=
  (relations R).mkQ (FreeLieAlgebra.of ℤ i)

theorem commute {R : ι → ι → Prop} {i j} (h : R i j) :
    ⁅letter R i, letter R j⁆ = 0 := by
  unfold letter
  rw [← LieHom.map_lie, LieIdeal.mkQ_eq_zero]
  exact LieSubmodule.subset_lieSpan ⟨i,j,h,rfl⟩

def descend {R : Type*} [CommRing R] {F : Type*} [LieRing F]
    [LieAlgebra R F] [LieAlgebra R L] (I : LieIdeal R F)
    (f : F →ₗ⁅R⁆ L) (h : I ≤ f.ker) : (F ⧸ I) →ₗ⁅R⁆ L :=
  { I.toSubmodule.liftQ f.toLinearMap h with
    map_lie' := by
      intro u v
      obtain ⟨x,rfl⟩ := I.surjective_mkQ u
      obtain ⟨y,rfl⟩ := I.surjective_mkQ v
      rw [← LieHom.map_lie]
      exact f.map_lie x y }

def realize (R : ι → ι → Prop) (f : ι → L)
    (h : ∀ i j, R i j → ⁅f i, f j⁆ = 0) : Presented R →ₗ⁅ℤ⁆ L :=
  descend (relations R) (FreeLieAlgebra.lift ℤ f) (by
    refine LieSubmodule.lieSpan_le.mpr ?_
    rintro _ ⟨i,j,hr,rfl⟩
    change FreeLieAlgebra.lift ℤ f ⁅_, _⁆ = 0
    rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      FreeLieAlgebra.lift_of_apply]
    exact h i j hr)

@[simp] theorem realize_letter (R : ι → ι → Prop) (f : ι → L)
    (h : ∀ i j, R i j → ⁅f i, f j⁆ = 0) (i : ι) :
    realize R f h (letter R i) = f i :=
  FreeLieAlgebra.lift_of_apply (R := ℤ) f i

def killingRelations (L : Type*) [LieRing L] : Submodule ℤ (L ⊗[ℤ] L) :=
  Submodule.span ℤ {u |
    (∃ x y : L, u = x ⊗ₜ[ℤ] y - y ⊗ₜ[ℤ] x) ∨
    (∃ x y z : L, u = ⁅x,y⁆ ⊗ₜ[ℤ] z - x ⊗ₜ[ℤ] ⁅y,z⁆)}

abbrev Killing (L : Type*) [LieRing L] := (L ⊗[ℤ] L) ⧸ killingRelations L

def pair (x y : L) : Killing L :=
  (killingRelations L).mkQ (x ⊗ₜ[ℤ] y)

theorem symmetric (x y : L) : pair x y = pair y x := by
  unfold pair
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inl ⟨x,y,rfl⟩)

theorem invariant (x y z : L) : pair ⁅x,y⁆ z = pair x ⁅y,z⁆ := by
  unfold pair
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (.inr ⟨x,y,z,rfl⟩)

def rightFixed (y : L) : L →ₗ[ℤ] Killing L :=
  (killingRelations L).mkQ.comp ((TensorProduct.mk ℤ L L).flip y)

theorem rightFixed_apply (x y : L) : rightFixed y x = pair x y := rfl

variable {T : Type*} [AddCommGroup T]

def fromPairing (f : L →ₗ[ℤ] L →ₗ[ℤ] T) (hs : ∀ x y, f x y = f y x)
    (hi : ∀ x y z, f ⁅x,y⁆ z = f x ⁅y,z⁆) : Killing L →ₗ[ℤ] T :=
  (killingRelations L).liftQ (TensorProduct.lift f) (by
    apply Submodule.span_le.mpr
    rintro _ (⟨x,y,rfl⟩ | ⟨x,y,z,rfl⟩)
    · change TensorProduct.lift f (_ - _) = 0
      rw [map_sub, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, hs, sub_self]
    · change TensorProduct.lift f (_ - _) = 0
      rw [map_sub, TensorProduct.lift.tmul,
        TensorProduct.lift.tmul, hi, sub_self])

@[simp] theorem fromPairing_pair (f : L →ₗ[ℤ] L →ₗ[ℤ] T)
    (hs : ∀ x y, f x y = f y x) (hi : ∀ x y z, f ⁅x,y⁆ z = f x ⁅y,z⁆) (x y : L) :
    fromPairing f hs hi (pair x y) = f x y := TensorProduct.lift.tmul x y

end CommutingLeaves

end
end CommutingLifts
