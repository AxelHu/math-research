module

public import FourGame.Tensor

@[expose] public section

/-!
# Finite tensor products in the computational basis

The matrix of a product of local linear maps has entries given by
products of local matrix entries. The resulting map sends product
vectors to product vectors, and agrees with the earlier direct action
when the maps are monomial.
-/

noncomputable section

namespace FourGame

open Finset
open scoped InnerProductSpace ComplexConjugate

abbrev Operator (X : Type*) := Space X →ₗ[ℂ] Space X

variable {X I : Type*}

theorem coord_sum {J : Type*} (s : Finset J) (v : J → Space X) (y : X) :
    (∑ j ∈ s, v j).ofLp y = ∑ j ∈ s, (v j).ofLp y := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

theorem ket_expand [Fintype X] [DecidableEq X] (v : Space X) :
    (∑ x, v.ofLp x • ket x) = v := by
  apply PiLp.ext
  intro y
  simp only [coord_sum, PiLp.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

theorem op_ext [Fintype X] [DecidableEq X] {A B : Operator X}
    (h : ∀ x, A (ket x) = B (ket x)) : A = B := by
  apply LinearMap.ext
  intro v
  rw [← ket_expand v]
  simp only [map_sum, map_smul, h]

theorem symmetric_on_kets [Fintype X] [DecidableEq X] (A : Operator X)
    (h : ∀ x y, ⟪A (ket x),ket y⟫_ℂ = ⟪ket x,A (ket y)⟫_ℂ) : A.IsSymmetric := by
  intro u v
  rw [← ket_expand u, ← ket_expand v]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]

variable [Fintype I]

def pureTensor (v : I → Space X) : Space (I → X) :=
  WithLp.toLp 2 (fun y => ∏ i, (v i).ofLp (y i))

theorem pureTensor_apply (v : I → Space X) (y : I → X) :
    (pureTensor v).ofLp y = ∏ i, (v i).ofLp (y i) := rfl

theorem pureTensor_smul (v : I → Space X) (c : I → ℂ) :
    pureTensor (fun i => c i • v i) = (∏ i, c i) • pureTensor v := by
  apply PiLp.ext
  intro y
  simp only [pureTensor_apply, PiLp.smul_apply, smul_eq_mul, prod_mul_distrib]

variable [DecidableEq I] [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq I] in
theorem pureTensor_ket (x : I → X) :
    pureTensor (fun i => ket (x i)) = ket x := by
  apply PiLp.ext
  intro y
  simp only [pureTensor_apply, ket_apply]
  by_cases he : y = x
  · subst y
    simp
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext he)
  rw [ite_eq_right he]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [DecidableEq X] in
theorem inner_pureTensor (u v : I → Space X) :
    ⟪pureTensor u, pureTensor v⟫_ℂ = ∏ i, ⟪u i, v i⟫_ℂ := by
  simp only [PiLp.inner_apply, pureTensor_apply, RCLike.inner_apply, map_prod,
    ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => (v i).ofLp x * conj ((u i).ofLp x))).symm

def jointOp (A : I → Operator X) : Operator (I → X) where
  toFun v := ∑ x, v.ofLp x • pureTensor (fun i => A i (ket (x i)))
  map_add' u v := by
    simp only [PiLp.add_apply, add_smul, sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

variable (A : I → Operator X)

theorem jointOp_apply (v : Space (I → X)) :
    jointOp A v = ∑ x, v.ofLp x • pureTensor (fun i => A i (ket (x i))) := rfl

theorem jointOp_ket (x : I → X) :
    jointOp A (ket x) = pureTensor (fun i => A i (ket (x i))) := by
  simp only [jointOp_apply, ket_apply, ite_smul, one_smul, zero_smul, sum_ite_eq',
    mem_univ, ite_true]

theorem jointOp_entries (x y : I → X) :
    (jointOp A (ket x)).ofLp y = ∏ i, (A i (ket (x i))).ofLp (y i) := by
  rw [jointOp_ket, pureTensor_apply]

theorem jointOp_product (v : I → Space X) :
    jointOp A (pureTensor v) = pureTensor (fun i => A i (v i)) := by
  apply PiLp.ext
  intro y
  have he (i : I) : (A i (v i)).ofLp (y i) =
      ∑ x, (v i).ofLp x * (A i (ket x)).ofLp (y i) := by
    have hu := congrArg (A i) (ket_expand (v i))
    rw [map_sum] at hu
    rw [← hu, coord_sum]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
  simp only [jointOp_apply, coord_sum, PiLp.smul_apply, pureTensor_apply, smul_eq_mul,
    he, Fintype.prod_sum, prod_mul_distrib]

theorem jointOp_symmetric (h : ∀ i, (A i).IsSymmetric) : (jointOp A).IsSymmetric := by
  apply symmetric_on_kets
  intro x y
  rw [jointOp_ket, jointOp_ket, ← pureTensor_ket y, ← pureTensor_ket x,
    inner_pureTensor, inner_pureTensor]
  exact prod_congr rfl fun i _ => h i _ _

theorem jointOp_monomial (U : I → Monomial X) :
    jointOp (fun i => (U i).op) = (Monomial.tensor U).op := by
  apply op_ext
  intro x
  apply PiLp.ext
  intro y
  rw [jointOp_entries, Monomial.tensor_entries]

end FourGame
