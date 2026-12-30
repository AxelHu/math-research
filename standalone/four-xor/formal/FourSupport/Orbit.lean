module

public import FourReverse.Tensor

@[expose] public section

/-!
# The orbit under the full local endomorphism algebra

The local action is a unital linear representation. Applying all
operators at one site to the shared vector gives an invariant space
whose dimension is at most the square of the local dimension.
-/

noncomputable section

namespace FourSupport

open FourGame FourReverse Finset
open scoped InnerProductSpace ComplexConjugate

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem at_entries (i : I) (A : Operator X) (x y : I → X) :
    (atPlayer i A (ket x)).ofLp y =
      (A (ket (x i))).ofLp (y i) * ∏ j ∈ univ.erase i, (ket (x j)).ofLp (y j) := by
  rw [atPlayer, jointOp_entries, ← mul_prod_erase _ _ (mem_univ i)]
  simp only [ite_true]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [ite_eq_right (mem_erase.mp hj).1,LinearMap.id_apply]

def action (i : I) : Operator X →ₗ[ℂ] Operator (I → X) where
  toFun := atPlayer i
  map_add' A B := by
    apply op_ext
    intro x
    apply PiLp.ext
    intro y
    simp only [LinearMap.add_apply,PiLp.add_apply,at_entries,add_mul]
  map_smul' c A := by
    apply op_ext
    intro x
    apply PiLp.ext
    intro y
    simp only [LinearMap.smul_apply,PiLp.smul_apply,at_entries,smul_eq_mul,
      RingHom.id_apply,mul_assoc]

theorem at_id (i : I) : atPlayer i (LinearMap.id : Operator X) = LinearMap.id := by
  apply op_ext
  intro x
  simp only [atPlayer,ite_self,jointOp_ket,LinearMap.id_apply,pureTensor_ket]

theorem at_comp (i : I) (A B : Operator X) :
    atPlayer i (A.comp B) = (atPlayer i A).comp (atPlayer i B) := by
  apply op_ext
  intro x
  simp only [atPlayer,LinearMap.comp_apply,jointOp_ket,jointOp_product]
  apply congrArg pureTensor
  funext j
  by_cases h : j = i <;> simp [h]

theorem at_apply (i : I) (A B : Operator X) (v : Space (I → X)) :
    atPlayer i (A.comp B) v = atPlayer i A (atPlayer i B v) :=
  LinearMap.congr_fun (at_comp i A B) v

theorem at_adjoint (i : I) {A B : Operator X}
    (h : ∀ u v, ⟪A u, v⟫_ℂ = ⟪u, B v⟫_ℂ) (u v : Space (I → X)) :
    ⟪atPlayer i A u, v⟫_ℂ = ⟪u, atPlayer i B v⟫_ℂ := by
  have hket (x y : I → X) :
      ⟪atPlayer i A (ket x),ket y⟫_ℂ = ⟪ket x,atPlayer i B (ket y)⟫_ℂ := by
    rw [atPlayer,atPlayer,jointOp_ket,jointOp_ket,← pureTensor_ket x,← pureTensor_ket y,
      inner_pureTensor,inner_pureTensor]
    apply prod_congr rfl
    intro j _
    by_cases he : j = i <;> simp [he,h]
  rw [← ket_expand u,← ket_expand v]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,hket]

def orbit (i : I) (ψ : Space (I → X)) : Submodule ℂ (Space (I → X)) :=
  LinearMap.range ((action i).flip ψ)

theorem mem_orbit (i : I) (ψ : Space (I → X)) : ψ ∈ orbit i ψ :=
  ⟨LinearMap.id,LinearMap.congr_fun (at_id i) ψ⟩

theorem orbit_stable (i : I) (ψ : Space (I → X)) (B : Operator X)
    {v : Space (I → X)} (hv : v ∈ orbit i ψ) : atPlayer i B v ∈ orbit i ψ := by
  obtain ⟨A,rfl⟩ := hv
  exact ⟨B.comp A,at_apply i B A ψ⟩

theorem orbit_dim (i : I) (ψ : Space (I → X)) :
    Module.finrank ℂ (orbit i ψ) ≤ Fintype.card X ^ 2 := by
  refine (LinearMap.finrank_range_le ((action i).flip ψ)).trans_eq ?_
  rw [Module.finrank_linearMap,finrank_euclideanSpace,sq]

end FourSupport
