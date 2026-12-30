module
public import CommutingLifts.BicumulantsTrace

/-!
# Dual bases for repeated signed tensor blocks
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Matrix
namespace Square

variable {G Y K : Type*} [Fintype G] [Field K]
  {J : G → Type*} [∀ g, Fintype (J g)]

theorem left_tensor [∀ g, DecidableEq (J g)] [DecidableEq (∀ g, J g)]
    (U A : ∀ g, Matrix (J g) (J g) K)
    (h : ∀ g, U g * A g = 1) :
    tensor U * tensor A = 1 := by
  rw [tensor_mul]
  ext i j
  simp only [tensor,of_apply,h,Matrix.one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

variable [Fintype Y]

theorem left_copies [DecidableEq G] [DecidableEq Y] (a : G → K) (U A : Matrix Y Y K)
    (ha : ∀ i, a i ≠ 0) (h : U * A = 1) :
    copies (fun i => (a i)⁻¹) U * copies a A = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hij : i = j
    · subst j
      have he := congrArg (fun B : Matrix Y Y K => B u v) h
      change (U * A) u v = (1 : Matrix Y Y K) u v at he
      rw [Matrix.mul_apply,Matrix.one_apply] at he
      simp only [copies,of_apply,ite_true,Matrix.one_apply,Prod.mk.injEq,true_and]
      refine Eq.trans ?_ he
      apply sum_congr rfl
      intro k _
      rw [mul_mul_mul_comm,inv_mul_cancel₀ (ha _),one_mul]
    · simp [copies,hij]
  · intro k _ hi
    simp [copies,Ne.symm hi]

theorem cancel_copies (a : G → K) (U : Matrix Y Y K)
    (x : G × Y → K) (i : G) (u : Y) :
    ∑ j, copies (fun b => (a b)⁻¹) U (i,u) j * x j =
      (a i)⁻¹ * ∑ v, U u v * x (i,v) := by
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · simp [copies,mul_sum,mul_assoc]
  · intro k _ hi
    simp [copies,Ne.symm hi]

end Square

end Bicumulants

end
end CommutingLifts
