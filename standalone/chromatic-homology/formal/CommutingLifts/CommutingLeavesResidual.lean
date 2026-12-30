module
public import CommutingLifts.CommutingLeavesCoordinates

/-!
# The difference map factors through invariant pairs and kills the mixed relations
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

def T (a b : A) (x y : L) : D R (A ⊗[R] L) :=
  join R A L (includeI R A (delta R a b)) (x ⊗ₜ[R] y)

theorem T_eq (a b : A) (x y : L) :
    T R a b x y = E R a b x y - E R (a*b) 1 x y := by
  rw [T, delta_val, map_sub, LinearMap.sub_apply, join_apply, join_apply]

theorem T_one (a : A) (x y : L) : T R a 1 x y = 0 := by
  rw [T_eq, mul_one, sub_self]

theorem T_boundary (a b c : A) (x y z : L) :
    T R (a*b) c ⁅x,y⁆ z - T R (a*c) b ⁅x,z⁆ y - T R a (b*c) x ⁅y,z⁆ = 0 := by
  have h := E_boundary R (a*b*c) 1 1 x y z
  simp only [mul_one] at h
  rw [T_eq, T_eq, T_eq, mul_right_comm a c b, ← mul_assoc]
  calc
    _ = (E R (a*b) c ⁅x,y⁆ z - E R (a*c) b ⁅x,z⁆ y - E R a (b*c) x ⁅y,z⁆) -
        (E R (a*b*c) 1 ⁅x,y⁆ z - E R (a*b*c) 1 ⁅x,z⁆ y -
          E R (a*b*c) 1 x ⁅y,z⁆) := by abel
    _ = 0 := by rw [E_boundary, h, sub_self]

theorem T_invariant (a b : A) (x y z : L) : T R a b ⁅x,y⁆ z = T R a b x ⁅y,z⁆ := by
  have h := T_boundary R a 1 b x y z
  rw [T_one, sub_zero, mul_one, one_mul] at h
  exact sub_eq_zero.mp h

theorem T_rule (a b c : A) (x y z : L) :
    T R a (b*c) ⁅x,y⁆ z - T R (a*b) c ⁅x,y⁆ z - T R (a*c) b ⁅x,y⁆ z = 0 := by
  have h := T_boundary R a b c x y z
  have e := T_boundary R (a*c) b 1 x y z
  rw [T_one, zero_sub, mul_one, mul_one, ← T_invariant] at e
  rw [← T_invariant, ← neg_neg (T R (a*c) b ⁅x,z⁆ y), sub_eq_zero.mp e, sub_neg_eq_add] at h
  rw [← sub_eq_zero.mp h, add_sub_cancel_left, sub_self]

theorem join_moves (i : I R A) (x y z : L) :
    join R A L (includeI R A i) (⁅x,y⁆ ⊗ₜ[R] z) =
    join R A L (includeI R A i) (x ⊗ₜ[R] ⁅y,z⁆) := by
  induction i using delta_induction R with
  | step a b => exact T_invariant R a b x y z
  | add i j hi hj =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hi, hj]

theorem join_square (i j : I R A) (x y z : L) :
    join R A L (includeI R A (product R i j)) (⁅x,y⁆ ⊗ₜ[R] z) = 0 := by
  induction i using delta_induction R with
  | add i k hi hk =>
    have e : product R (i+k) j = product R i j + product R k j := by
      apply eq_of_include_eq
      change (includeI R A (i+k)) * includeI R A j = _
      rw [map_add, add_mul, map_add]
      rfl
    rw [e, map_add, map_add, LinearMap.add_apply, hi, hk, zero_add]
  | step a b =>
    induction j using delta_induction R with
    | add i k hi hk =>
      have e : product R (delta R a b) (i+k) =
          product R (delta R a b) i + product R (delta R a b) k := by
        apply eq_of_include_eq
        change (includeI R A (delta R a b)) * includeI R A (i+k) = _
        rw [map_add, mul_add, map_add]
        rfl
      rw [e, map_add, map_add, LinearMap.add_apply, hi, hk, zero_add]
    | step c d =>
      rw [delta_mul, map_sub, map_sub, map_sub, map_sub, LinearMap.sub_apply,
        LinearMap.sub_apply]
      exact T_rule R (a*c) b d x y z

variable (L) in
def reduceN (i : I R A) : N R L →ₗ[R] D R (A ⊗[R] L) :=
  factorN R (join R A L (includeI R A i)) (join_moves R i)

variable (A L) in
def fromI : I R A ⊗[R] N R L →ₗ[R] D R (A ⊗[R] L) :=
  TensorProduct.lift (show I R A →ₗ[R] N R L →ₗ[R] D R (A ⊗[R] L) from
    { toFun := reduceN R L
      map_add' := by
        intro i j
        apply LinearMap.ext
        intro u
        obtain ⟨v,rfl⟩ := (invRel R L).mkQ_surjective u
        change join R A L (includeI R A (i+j)) v = join R A L (includeI R A i) v +
          join R A L (includeI R A j) v
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c i
        apply LinearMap.ext
        intro u
        obtain ⟨v,rfl⟩ := (invRel R L).mkQ_surjective u
        change join R A L (includeI R A (c • i)) v = c • join R A L (includeI R A i) v
        rw [map_smul, map_smul, LinearMap.smul_apply] })

variable (A L) in
def residueMap : P R A L →ₗ[R] D R (A ⊗[R] L) :=
  (squares R A L).liftQ (fromI R A L) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,x,y,z,rfl⟩
    exact join_square R i j x y z)

@[simp] theorem residueMap_apply (a b : A) (x y : L) :
    residueMap R A L (differential R a b x y) = T R a b x y := rfl

end Current

end CommutingLeaves

end
end CommutingLifts
