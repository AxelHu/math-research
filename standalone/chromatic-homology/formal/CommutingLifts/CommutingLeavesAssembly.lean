module
public import CommutingLifts.CommutingLeavesResidual

/-!
# Integral splitting of the ordered current quotient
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

theorem D_induction {B : D R (A ⊗[R] L) → Prop} (d : D R (A ⊗[R] L))
    (step : ∀ a b x y, B (E R a b x y)) (add : ∀ u v, B u → B v → B (u+v)) : B d := by
  obtain ⟨q,rfl⟩ := (rel R (A ⊗[R] L)).mkQ_surjective d
  induction q using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact add _ _ hu hv
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | add s t hs ht => rw [TensorProduct.add_tmul, map_add]; exact add _ _ hs ht
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | add s t hs ht => rw [TensorProduct.tmul_add, map_add]; exact add _ _ hs ht
      | tmul b y => exact step a b x y

theorem P_induction {B : P R A L → Prop} (p : P R A L)
    (step : ∀ a b x y, B (differential R a b x y)) (add : ∀ u v, B u → B v → B (u+v)) :
    B p := by
  obtain ⟨q,rfl⟩ := (squares R A L).mkQ_surjective p
  induction q using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add]; exact add _ _ hu hv
  | tmul i v =>
    induction i using delta_induction R with
    | add j k hj hk => rw [TensorProduct.add_tmul, map_add]; exact add _ _ hj hk
    | step a b =>
      obtain ⟨w,rfl⟩ := (invRel R L).mkQ_surjective v
      induction w using TensorProduct.inductionOn with
      | add s t hs ht => rw [map_add, TensorProduct.tmul_add, map_add]; exact add _ _ hs ht
      | tmul x y => exact step a b x y

theorem base_induction {B : A ⊗[R] D R L → Prop} (d : A ⊗[R] D R L)
    (step : ∀ a x y, B (a ⊗ₜ[R] ordered R x y)) (add : ∀ u v, B u → B v → B (u+v)) :
    B d := by
  induction d using TensorProduct.inductionOn with
  | add u v hu hv => exact add _ _ hu hv
  | tmul a v =>
    obtain ⟨w,rfl⟩ := (rel R L).mkQ_surjective v
    induction w using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add, TensorProduct.tmul_add]; exact add _ _ hs ht
    | tmul x y => exact step a x y

@[simp] theorem first_place (d : A ⊗[R] D R L) : first R A L (place R A L d) = d := by
  induction d using base_induction R with
  | step a x y => rw [place_apply, first_apply, mul_one]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

@[simp] theorem second_place (d : A ⊗[R] D R L) : second R A L (place R A L d) = 0 := by
  induction d using base_induction R with
  | step a x y =>
    rw [place_apply, second_apply, differential, delta_one, TensorProduct.zero_tmul, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv, zero_add]

@[simp] theorem first_residue (p : P R A L) : first R A L (residueMap R A L p) = 0 := by
  induction p using P_induction R with
  | step a b x y =>
    rw [residueMap_apply, T_eq, map_sub, first_apply, first_apply, mul_one, sub_self]
  | add u v hu hv => rw [map_add, map_add, hu, hv, zero_add]

@[simp] theorem second_residue (p : P R A L) : second R A L (residueMap R A L p) = p := by
  induction p using P_induction R with
  | step a b x y =>
    rw [residueMap_apply, T_eq, map_sub, second_apply,
      ← place_apply, second_place, sub_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

theorem recover (q : D R (A ⊗[R] L)) :
    place R A L (first R A L q) + residueMap R A L (second R A L q) = q := by
  induction q using D_induction R with
  | step a b x y =>
    rw [first_apply, second_apply, place_apply, residueMap_apply, T_eq, add_sub_cancel]
  | add u v hu hv =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hu, hv]

variable (A L) in
def directedEquiv : D R (A ⊗[R] L) ≃ₗ[R] (A ⊗[R] D R L) × P R A L where
  toLinearMap := (first R A L).prod (second R A L)
  invFun w := place R A L w.1 + residueMap R A L w.2
  left_inv := recover R
  right_inv := by
    rintro ⟨d,p⟩
    change (first R A L (place R A L d + residueMap R A L p),
      second R A L (place R A L d + residueMap R A L p)) = (d,p)
    rw [map_add, map_add, first_place, second_place, first_residue, second_residue,
      add_zero, zero_add]

theorem directedEquiv_apply (a b : A) (x y : L) :
    directedEquiv R A L (E R a b x y) =
      ((a*b) ⊗ₜ[R] ordered R x y, differential R a b x y) := rfl

end Current

end CommutingLeaves

end
end CommutingLifts
