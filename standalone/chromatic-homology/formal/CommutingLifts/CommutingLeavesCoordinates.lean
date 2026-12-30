module
public import CommutingLifts.CommutingLeavesPointed

/-!
# The two projections of a current and the ordered section
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Current

open scoped TensorProduct

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L]

variable (A L) in
def firstMap : (A ⊗[R] L) ⊗[R] (A ⊗[R] L) →ₗ[R] A ⊗[R] D R L :=
  (TensorProduct.map (mult R A) (rel R L).mkQ).comp
    (TensorProduct.tensorTensorTensorComm R A L A L).toLinearMap

theorem firstMap_apply (a b : A) (x y : L) :
    firstMap R A L ((a ⊗ₜ[R] x) ⊗ₜ[R] (b ⊗ₜ[R] y)) = (a*b) ⊗ₜ[R] ordered R x y := rfl

variable (A L) in
def first : D R (A ⊗[R] L) →ₗ[R] A ⊗[R] D R L :=
  descend R _ (firstMap R A L) (by
    intro a b c x y z
    rw [firstMap_apply, firstMap_apply, firstMap_apply, mul_right_comm a c b, ← mul_assoc,
      ← TensorProduct.tmul_sub, ← TensorProduct.tmul_sub, jac, TensorProduct.tmul_zero])

@[simp] theorem first_apply (a b : A) (x y : L) :
    first R A L (E R a b x y) = (a*b) ⊗ₜ[R] ordered R x y := rfl

variable (A L) in
def secondMap : (A ⊗[R] L) ⊗[R] (A ⊗[R] L) →ₗ[R] P R A L :=
  (squares R A L).mkQ.comp ((TensorProduct.map (correction R A) (invRel R L).mkQ).comp
    (TensorProduct.tensorTensorTensorComm R A L A L).toLinearMap)

variable (A L) in
def second : D R (A ⊗[R] L) →ₗ[R] P R A L :=
  descend R _ (secondMap R A L) (fun a b c x y z => differential_rule R a b c x y z)

@[simp] theorem second_apply (a b : A) (x y : L) :
    second R A L (E R a b x y) = differential R a b x y := rfl

variable (A L) in
def join : (A ⊗[R] A) →ₗ[R] (L ⊗[R] L) →ₗ[R] D R (A ⊗[R] L) :=
  TensorProduct.curry ((rel R (A ⊗[R] L)).mkQ.comp
    (TensorProduct.tensorTensorTensorComm R A A L L).toLinearMap)

@[simp] theorem join_apply (a b : A) (x y : L) :
    join R A L (a ⊗ₜ[R] b) (x ⊗ₜ[R] y) = E R a b x y := rfl

variable (L) in
def atOne (a : A) : D R L →ₗ[R] D R (A ⊗[R] L) :=
  factorD R (join R A L (a ⊗ₜ[R] 1)) (by
    intro x y z
    rw [join_apply, join_apply, join_apply]
    simpa only [mul_one] using E_boundary R a 1 1 x y z)

@[simp] theorem atOne_apply (a : A) (x y : L) :
    atOne R L a (ordered R x y) = E R a 1 x y := rfl

variable (A L) in
def place : A ⊗[R] D R L →ₗ[R] D R (A ⊗[R] L) :=
  TensorProduct.lift (show A →ₗ[R] D R L →ₗ[R] D R (A ⊗[R] L) from
    { toFun := atOne R L
      map_add' := by
        intro a b
        apply LinearMap.ext
        intro u
        obtain ⟨v,rfl⟩ := (rel R L).mkQ_surjective u
        change join R A L ((a+b) ⊗ₜ[R] 1) v =
          join R A L (a ⊗ₜ[R] 1) v + join R A L (b ⊗ₜ[R] 1) v
        rw [TensorProduct.add_tmul, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c a
        apply LinearMap.ext
        intro u
        obtain ⟨v,rfl⟩ := (rel R L).mkQ_surjective u
        change join R A L ((c • a) ⊗ₜ[R] 1) v = c • join R A L (a ⊗ₜ[R] 1) v
        rw [← TensorProduct.smul_tmul', map_smul, LinearMap.smul_apply] })

@[simp] theorem place_apply (a : A) (x y : L) :
    place R A L (a ⊗ₜ[R] ordered R x y) = E R a 1 x y := rfl

end Current

end CommutingLeaves

end
end CommutingLifts
