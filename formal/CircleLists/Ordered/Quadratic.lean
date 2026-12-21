import CircleLists.Ordered.Operator

/-! Quadratic-form bounds against a scalar multiple of identity, also in the presence of signed kernels. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z : Type*} [Fintype Z]

def quad (A : Matrix Z Z ℂ) (x : Z → ℂ) := (star x ⬝ᵥ (A *ᵥ x)).re

theorem quad_sum (A : Matrix Z Z ℂ) (x : Z → ℂ) :
    quad A x = ∑ z, ∑ y, (conj (x z) * (A z y * x y)).re := by
  simp only [quad,dotProduct,mulVec,Pi.star_apply,Complex.star_def,
    Finset.mul_sum,Complex.re_sum]

theorem quad_self (x : Z → ℂ) :
    (star x ⬝ᵥ x).re = ∑ z, ‖x z‖^2 := by
  rw [dotProduct_comm]
  simp only [dotProduct,Complex.re_sum,Pi.star_apply,Complex.star_def,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

variable [DecidableEq Z] {A : Matrix Z Z ℂ} {M : ℝ}

theorem scalar_bound (h : A.IsHermitian) (he : ∀ x : Z → ℂ,
    quad A x ≤ M * (star x ⬝ᵥ x).re) : A ≤ M • (1 : Matrix Z Z ℂ) := by
  rw [Matrix.le_iff]
  apply PosSemidef.of_dotProduct_mulVec_nonneg
    ((hermitian_scale isHermitian_one M).sub h)
  intro x
  rw [Complex.nonneg_iff]
  constructor
  · rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg]
    erw [Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_smul,Complex.real_smul,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact he x
  · exact (((hermitian_scale isHermitian_one M).sub h).im_star_dotProduct_mulVec_self x).symm

open scoped Matrix.Norms.L2Operator

theorem scalar_of_norm (h : A.IsHermitian) (hA : ‖A‖ ≤ M) :
    A ≤ M • (1 : Matrix Z Z ℂ) := by
  apply scalar_bound h
  intro x
  let u := (EuclideanSpace.equiv Z ℂ).symm x
  let v := (EuclideanSpace.equiv Z ℂ).symm (A *ᵥ x)
  have hu : (star x ⬝ᵥ x).re = ‖u‖^2 := by
    rw [show star x ⬝ᵥ x = ((‖u‖^2:ℝ):ℂ) from vector_norm u,Complex.ofReal_re]
  have hh : star x ⬝ᵥ (A *ᵥ x) = inner ℂ u v := by
    rw [dotProduct_comm,EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  have hv : ‖v‖ ≤ M * ‖u‖ := (Matrix.l2_opNorm_mulVec A u).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [quad,hu,hh]
  apply (Complex.re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  linarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg u)]

end CircleLists.Ordered
