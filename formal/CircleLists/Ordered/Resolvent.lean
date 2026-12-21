import CircleLists.Ordered.OrderedKernel

/-! The inverse of identity plus a positive matrix, including its exact energy and difference identities. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

variable {Z W : Type*} [Fintype Z]

theorem congruence [Finite W] {A B : Matrix Z Z ℂ} (h : A ≤ B) (K : Matrix W Z ℂ) :
    K * A * Kᴴ ≤ K * B * Kᴴ := by
  rw [Matrix.le_iff,←Matrix.sub_mul,←Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).mul_mul_conjTranspose_same K

variable [DecidableEq Z]

def resolvent (B : Matrix Z Z ℂ) := (1+B)⁻¹

namespace Resolvent

variable {A B : Matrix Z Z ℂ} (hB : B.PosSemidef)

include hB

omit [Fintype Z] in
theorem positive : (1+B).PosDef := PosDef.one.add_posSemidef hB

theorem inverse_pos : (resolvent B).PosDef := (positive hB).inv

theorem left : resolvent B * (1+B) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (positive hB).isUnit)

theorem right : (1+B) * resolvent B = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (positive hB).isUnit)

theorem adjoint : (resolvent B)ᴴ = resolvent B := (inverse_pos hB).isHermitian

theorem energy :
    resolvent B * B * resolvent B = resolvent B - resolvent B * resolvent B := by
  have h := left hB
  rw [Matrix.mul_add,Matrix.mul_one] at h
  have he : resolvent B * B = 1 - resolvent B := eq_sub_of_add_eq' h
  rw [he,Matrix.sub_mul,Matrix.one_mul]

theorem contraction : resolvent B ≤ 1 := by
  have hg := gram_psd (1-resolvent B)
  have hh := hB.mul_mul_conjTranspose_same (resolvent B)
  rw [adjoint hB,energy hB] at hh
  rw [gram,conjTranspose_sub,conjTranspose_one,adjoint hB,
    Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one] at hg
  rw [Matrix.le_iff]
  convert hg.add hh using 1
  abel

theorem difference (hA : A.PosSemidef) :
    resolvent A - resolvent B = resolvent B * (B-A) * resolvent A := by
  rw [show B-A = (1+B)-(1+A) by abel,Matrix.mul_sub,Matrix.sub_mul,
    left hB,Matrix.one_mul,Matrix.mul_assoc,right hA,Matrix.mul_one]

end Resolvent

end CircleLists.Ordered
