module
public import CommutingLifts.CommutingLeavesDirected

/-!
# Products of differences along the diagonal
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

namespace Current

open scoped TensorProduct

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

def diagonalIdeal (A : Type*) [CommRing A] [Algebra R A] : Submodule R (A ⊗[R] A) :=
  (KaehlerDifferential.ideal R A).restrictScalars R

def I (A : Type*) [CommRing A] [Algebra R A] := ↥(diagonalIdeal R A)

instance instIGroup : AddCommGroup (I R A) := (diagonalIdeal R A).addCommGroup

instance instIModule : Module R (I R A) := (diagonalIdeal R A).module

def includeI (A : Type*) [CommRing A] [Algebra R A] : I R A →ₗ[R] A ⊗[R] A :=
  (diagonalIdeal R A).subtype

theorem eq_of_include_eq {i j : I R A} (h : includeI R A i = includeI R A j) :
    i = j := Subtype.ext h

def product (i j : I R A) : I R A :=
  ⟨includeI R A i * includeI R A j, (KaehlerDifferential.ideal R A).mul_mem_left _ j.property⟩

def mult (A : Type*) [CommRing A] [Algebra R A] : A ⊗[R] A →ₗ[R] A :=
  (Algebra.TensorProduct.lmul' R).toLinearMap

@[simp] theorem mult_apply (a b : A) : mult R A (a ⊗ₜ[R] b) = a*b := rfl

def correction (A : Type*) [CommRing A] [Algebra R A] : A ⊗[R] A →ₗ[R] I R A :=
  (LinearMap.id - ((TensorProduct.mk R A A).flip 1).comp (mult R A)).codRestrict
    (diagonalIdeal R A) (by
      intro z
      change mult R A (z - mult R A z ⊗ₜ[R] (1:A)) = 0
      rw [map_sub, mult_apply, mul_one, sub_self])

theorem correction_val (z : A ⊗[R] A) :
    includeI R A (correction R A z) = z - mult R A z ⊗ₜ[R] (1:A) := rfl

theorem correction_fixed (i : I R A) : correction R A (includeI R A i) = i := by
  have h : mult R A (includeI R A i) = 0 := i.property
  apply eq_of_include_eq
  rw [correction_val, h, TensorProduct.zero_tmul, sub_zero]

def delta (a b : A) : I R A := correction R A (a ⊗ₜ[R] b)

@[simp] theorem delta_val (a b : A) :
    includeI R A (delta R a b) = a ⊗ₜ[R] b - (a*b) ⊗ₜ[R] (1:A) := rfl

@[simp] theorem delta_one (a : A) : delta R a 1 = 0 := by
  apply eq_of_include_eq
  rw [delta_val, mul_one, sub_self, map_zero]

theorem delta_induction {P : I R A → Prop} (i : I R A)
    (step : ∀ a b, P (delta R a b))
    (add : ∀ x y, P x → P y → P (x+y)) : P i := by
  rw [← correction_fixed R i]
  induction (includeI R A i) using TensorProduct.inductionOn with
  | tmul a b => exact step a b
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

theorem delta_mul (a b c d : A) :
    product R (delta R a b) (delta R c d) =
    delta R (a*c) (b*d) - delta R (a*c*b) d - delta R (a*c*d) b := by
  apply eq_of_include_eq
  change includeI R A (delta R a b) * includeI R A (delta R c d) = includeI R A (delta R (a*c) (b*d)) -
    includeI R A (delta R (a*c*b) d) - includeI R A (delta R (a*c*d) b)
  simp only [delta_val, mul_sub, sub_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  simp only [mul_comm, mul_left_comm]
  abel

theorem delta_leibniz (a b c : A) :
    delta R a (b*c) - delta R (a*b) c - delta R (a*c) b =
      product R (delta R a b) (delta R 1 c) := by
  rw [delta_mul, mul_one]

end Current

end CommutingLeaves

end
end CommutingLifts
