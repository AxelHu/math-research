module
public import CommutingLifts.CommutingLeavesDifferences

/-!
# The differential term with the square imposed only on derived pairs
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

def squares (A L : Type*) [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] :
    Submodule R (I R A ⊗[R] N R L) :=
  Submodule.span R {t | ∃ (i j : I R A) (x y z : L), t = (product R i j) ⊗ₜ[R] pair R ⁅x,y⁆ z}

abbrev P (A L : Type*) [CommRing A] [Algebra R A] [LieRing L] [LieAlgebra R L] :=
  (I R A ⊗[R] N R L) ⧸ squares R A L

def differential (a b : A) (x y : L) : P R A L :=
  (squares R A L).mkQ (delta R a b ⊗ₜ[R] pair R x y)

theorem square_zero (i j : I R A) (x y z : L) :
    (squares R A L).mkQ ((product R i j) ⊗ₜ[R] pair R ⁅x,y⁆ z) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨i,j,x,y,z,rfl⟩

theorem differential_rule (a b c : A) (x y z : L) :
    differential R (a*b) c ⁅x,y⁆ z - differential R (a*c) b ⁅x,z⁆ y -
    differential R a (b*c) x ⁅y,z⁆ = 0 := by
  have e := square_zero R (delta R a b) (delta R 1 c) x y z
  rw [← delta_leibniz, TensorProduct.sub_tmul, TensorProduct.sub_tmul, map_sub, map_sub,
    move] at e
  unfold differential
  rw [move, swap, TensorProduct.tmul_neg, map_neg]
  rw [sub_neg_eq_add, sub_eq_zero, add_comm]
  exact (eq_add_of_sub_eq (sub_eq_zero.mp e)).symm

/-- Allow a test on pure currents when factoring out the entire boundary. -/
def descend (M : Type*) [AddCommGroup M] [Module R M]
    (f : (A ⊗[R] L) ⊗[R] (A ⊗[R] L) →ₗ[R] M)
    (h : ∀ (a b c : A) (x y z : L),
      f (((a*b) ⊗ₜ[R] ⁅x,y⁆) ⊗ₜ[R] (c ⊗ₜ[R] z)) -
      f (((a*c) ⊗ₜ[R] ⁅x,z⁆) ⊗ₜ[R] (b ⊗ₜ[R] y)) -
      f ((a ⊗ₜ[R] x) ⊗ₜ[R] ((b*c) ⊗ₜ[R] ⁅y,z⁆)) = 0) :
    D R (A ⊗[R] L) →ₗ[R] M :=
  factorD R f (by
    intro u v w
    induction u using TensorProduct.inductionOn with
    | add s t hs ht =>
      rw [add_lie, add_lie, TensorProduct.add_tmul, TensorProduct.add_tmul,
        TensorProduct.add_tmul, map_add, map_add, map_add, add_sub_add_comm, add_sub_add_comm,
        hs, ht, zero_add]
    | tmul a x =>
      induction v using TensorProduct.inductionOn with
      | add s t hs ht =>
        rw [lie_add, add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add,
          TensorProduct.tmul_add, map_add, map_add, map_add, add_sub_add_comm, add_sub_add_comm,
          hs, ht, zero_add]
      | tmul b y =>
        induction w using TensorProduct.inductionOn with
        | add s t hs ht =>
          rw [lie_add, lie_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
            TensorProduct.tmul_add, map_add, map_add, map_add, add_sub_add_comm,
            add_sub_add_comm, hs, ht, zero_add]
        | tmul c z => exact h a b c x y z)

def E (a b : A) (x y : L) : D R (A ⊗[R] L) := ordered R (a ⊗ₜ[R] x) (b ⊗ₜ[R] y)

theorem E_boundary (a b c : A) (x y z : L) :
    E R (a*b) c ⁅x,y⁆ z - E R (a*c) b ⁅x,z⁆ y - E R a (b*c) x ⁅y,z⁆ = 0 :=
  jac R (a ⊗ₜ[R] x) (b ⊗ₜ[R] y) (c ⊗ₜ[R] z)

end Current

end CommutingLeaves

end
end CommutingLifts
