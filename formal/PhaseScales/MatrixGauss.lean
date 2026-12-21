import PhaseScales.Principal
import PhaseDetection.Gauss
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Quadratic sums of nonsingular symmetric matrices

An orthogonal basis diagonalizes the form. Its change-of-basis determinant
appears squared, so only the quadratic character of the determinant enters
the answer.
-/

namespace PhaseScales

open Matrix Module LinearMap Finset PhaseDetection

variable {F I : Type*} [Field F] [Fintype I]

theorem dot_symm {A : Matrix I I F} (h : A.IsSymm) (x y : I → F) :
    x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
  rw [dotProduct_mulVec, ← h.eq, vecMul_transpose, h.eq, dotProduct_comm]

variable [DecidableEq I]

/-- Diagonalize with the original coordinate index type. -/
theorem diagonalize (hF : ringChar F ≠ 2) (A : Matrix I I F) (hs : A.IsSymm) :
    ∃ (e : (I → F) ≃ₗ[F] (I → F)) (d : I → F) (u : F), u ≠ 0 ∧
      (∀ x, x ⬝ᵥ A *ᵥ x = ∑ i, d i * (e x i) ^ 2) ∧
      ∏ i, d i = u ^ 2 * A.det := by
  letI := invertibleOfNonzero (Ring.two_ne_zero hF)
  let B := Matrix.toBilin' A
  have hB : LinearMap.IsSymm B := by
    constructor
    intro x y
    simp only [B, Matrix.toBilin'_apply']
    exact dot_symm hs _ _
  obtain ⟨b₀, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  let e : I ≃ Fin (finrank F (I → F)) := Fintype.equivFinOfCardEq (Module.finrank_pi F).symm
  let b := b₀.reindex e.symm
  let d := fun i => B (b i) (b i)
  have hd : LinearMap.BilinForm.toMatrix b B = diagonal d := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, diagonal_apply]
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
    · rw [if_neg hij]
      simp only [b, Basis.reindex_apply, Equiv.symm_symm]
      exact hb (e.injective.ne hij)
  let b₁ := Pi.basisFun F I
  let U := b₁.toMatrix b
  have hu : U.det ≠ 0 := by
    have hh := congrArg Matrix.det (b₁.toMatrix_mul_toMatrix_flip b)
    rw [det_mul, det_one] at hh
    exact left_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  refine ⟨b.equivFun, d, U.det, hu, ?_, ?_⟩
  · intro x
    rw [← Matrix.toBilin'_apply']
    change B x x = _
    rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b, hd]
    unfold dotProduct
    apply sum_congr rfl
    intro i _
    rw [mulVec_diagonal, Basis.equivFun_apply]
    ring
  · have hu' := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₁ b B
    have hm : LinearMap.BilinForm.toMatrix b₁ B = A := by
      rw [show b₁ = Pi.basisFun F I from rfl, LinearMap.BilinForm.toMatrix_basisFun]
      exact (Matrix.toBilin' (R₁ := F) (n := I)).symm_apply_apply A
    rw [hm, hd] at hu'
    have hdet := congrArg Matrix.det hu'
    rw [det_diagonal, det_mul, det_mul, det_transpose] at hdet
    rw [← hdet]
    unfold U
    ring

omit [Fintype I] in
private theorem char_sum (ψ : AddChar F ℂ) (g : I → F) (s : Finset I) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

variable [Fintype F] [DecidableEq F]

/-- Unnormalized quadratic sum. -/
noncomputable def matSum (ψ : AddChar F ℂ) (A : Matrix I I F) : ℂ :=
  ∑ x : I → F, ψ (x ⬝ᵥ A *ᵥ x)

theorem matSum_nonsingular (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (A : Matrix I I F) (hs : A.IsSymm) (ha : A.det ≠ 0) :
    matSum ψ A = (quadraticChar F A.det : ℂ) * (quadraticSum ψ 1) ^ Fintype.card I := by
  obtain ⟨e, d, u, hu, hd, he⟩ := diagonalize hF A hs
  have hn : ∀ i, d i ≠ 0 := by
    have hp : ∏ i, d i ≠ 0 := by rw [he]; exact mul_ne_zero (pow_ne_zero _ hu) ha
    exact fun i => prod_ne_zero_iff.mp hp i (mem_univ _)
  calc
    _ = ∑ x : I → F, ∏ i, ψ (d i * x i ^ 2) := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
      rw [hd, char_sum]
      rfl
    _ = ∏ i, quadraticSum ψ (d i) :=
      (Fintype.prod_sum (fun i x => ψ (d i * x ^ 2))).symm
    _ = ∏ i, (quadraticChar F (d i) : ℂ) * quadraticSum ψ 1 :=
      prod_congr rfl fun i _ => quadraticSum_eq hF hψ (hn i)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_univ, ← Int.cast_prod, ← map_prod, he,
        map_mul, quadraticChar_sq_one' hu, one_mul]

end PhaseScales
