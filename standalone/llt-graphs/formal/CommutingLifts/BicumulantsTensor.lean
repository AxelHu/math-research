module
public import CommutingLifts.BicumulantsSquare

/-!
# Invertibility for indexed tensor products and signed direct sums
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Matrix
namespace Square
variable {G K : Type*} [Fintype G] [Field K]
  {J : G → Type*} [∀ g, Fintype (J g)]

def tensor (A : ∀ g, Matrix (J g) (J g) K) : Matrix (∀ g, J g) (∀ g, J g) K :=
  .of fun i j => ∏ g, A g (i g) (j g)

theorem tensor_mul (A B : ∀ g, Matrix (J g) (J g) K) :
    tensor A * tensor B = tensor fun g => A g * B g := by
  ext i j
  simp only [Matrix.mul_apply,tensor,of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := J)
    (fun g k => A g (i g) k * B g k (j g))).symm

theorem tensor_invertible (A : ∀ g, Matrix (J g) (J g) K) (h : ∀ g, (A g).det ≠ 0) :
    (tensor A).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := tensor fun g => (A g)⁻¹)
  rw [tensor_mul]
  ext i j
  simp only [tensor,of_apply,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h _)),
    Matrix.one_apply,Fintype.prod_ite_zero,prod_const_one,funext_iff]

variable {Y : Type*} [Fintype Y]

def copies (a : G → K) (A : Matrix Y Y K) : Matrix (G × Y) (G × Y) K :=
  .of fun i j => if i.1 = j.1 then a i.1 * A i.2 j.2 else 0

theorem copies_invertible (a : G → K) (A : Matrix Y Y K) (ha : ∀ i, a i ≠ 0) (h : A.det ≠ 0) :
    (copies a A).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_left_inverse (B := copies (fun i => (a i)⁻¹) A⁻¹)
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (mem_univ _)]
  · by_cases hij : i = j
    · subst j
      have he := congrArg (fun B : Matrix Y Y K => B u v)
        (A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h))
      change (A⁻¹ * A) u v = _ at he
      rw [Matrix.mul_apply] at he
      simp only [copies,of_apply,ite_true,Matrix.one_apply,Prod.mk.injEq,true_and]
      rw [Matrix.one_apply] at he
      rw [← he]
      apply sum_congr rfl
      intro k _
      rw [mul_mul_mul_comm,inv_mul_cancel₀ (ha i),one_mul]
    · simp [copies,hij]
  · intro k _ hk
    simp [copies,hk.symm]

end Square

end Bicumulants

end
end CommutingLifts
