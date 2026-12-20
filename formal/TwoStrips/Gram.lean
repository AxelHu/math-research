import TwoStrips.Recurrence
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Row volumes without a choice of eigenvectors

The triangular comparison below works even for linearly dependent vectors.
For the shift system it is used in the opposite direction to Hadamard's
inequality, by bounding every monic combination from below.
-/

open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

namespace TwoStrips
noncomputable section

variable {r k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orthogonal_pivot (v : Fin r → E) (i : Fin r) :
    ⟪gramSchmidt ℝ v i, v i⟫ = ‖gramSchmidt ℝ v i‖^2 := by
  conv_lhs => rhs; rw [gramSchmidt_def'' ℝ v i]
  rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
  suffices (∑ j ∈ Finset.Iio i,
      ⟪gramSchmidt ℝ v i, (⟪gramSchmidt ℝ v j, v i⟫ / ‖gramSchmidt ℝ v j‖^2) •
        gramSchmidt ℝ v j⟫) = 0 by simpa using this
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j < i := Finset.mem_Iio.mp hj
  rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ v hji.ne', mul_zero]

theorem pivot_error_span (v : Fin r → E) (i : Fin r) :
    gramSchmidt ℝ v i - v i ∈ Submodule.span ℝ (v '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio ℝ v i]
  rw [gramSchmidt_def'' ℝ v i, sub_add_cancel_left]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)

/-- Determinant of the Gram matrix as a product of squared residuals. -/
theorem gram_det (v : Fin r → E) :
    (Matrix.of fun i j => ⟪v i, v j⟫).det =
      ∏ i, ‖gramSchmidt ℝ v i‖^2 := by
  let g := gramSchmidt ℝ v
  let c : Fin r → Fin r → ℝ := fun i j => ⟪g j, v i⟫ / ‖g j‖^2
  let L : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j =>
    (if j = i then 1 else 0) + (if j ∈ Finset.Iio i then c i j else 0)
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ⟪g j, v i⟫
  have hl : L.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    simp [L, hij.ne', hij.not_gt]
  have ha : A.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    exact gramSchmidt_inv_triangular ℝ v hij
  have hprod : Matrix.of (fun i j => ⟪v i, v j⟫) = A * Lᵀ := by
    ext i j
    rw [Matrix.of_apply, mul_apply]
    conv_lhs => rhs; rw [gramSchmidt_def'' ℝ v j]
    simp only [inner_add_right, inner_sum, real_inner_smul_right, transpose_apply, L,
      Matrix.of_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
      Finset.filter_univ_mem]
    congr 1
    · exact real_inner_comm _ _
    · apply Finset.sum_congr rfl
      intro l _
      change c j l * ⟪v i, g l⟫ = ⟪g l, v i⟫ * c j l
      rw [real_inner_comm, mul_comm]
  have hld : L.det = 1 := by
    rw [det_of_lowerTriangular L hl]
    simp [L]
  rw [hprod, det_mul, det_transpose, hld, mul_one, det_of_lowerTriangular A ha]
  exact Finset.prod_congr rfl fun i _ => orthogonal_pivot v i

variable {σ : Type*} [Fintype σ]

/-- The Euclidean realization of matrix rows. -/
def rowSpace (H : Matrix (Fin r) σ ℝ) (i : Fin r) : EuclideanSpace ℝ σ :=
  WithLp.toLp 2 (H i)

theorem row_volume (H : Matrix (Fin r) σ ℝ) :
    (H * Hᵀ).det = ∏ i, ‖gramSchmidt ℝ (rowSpace H) i‖^2 := by
  rw [← gram_det]
  congr 1
  ext i j
  rw [Matrix.of_apply, real_inner_comm]
  refine Eq.trans ?_ (EuclideanSpace.inner_eq_star_dotProduct
    (rowSpace H j) (rowSpace H i)).symm
  simp [rowSpace, dotProduct, mul_apply]

theorem gram_hadamard (H : Matrix (Fin r) σ ℝ)
    (hb : ∀ i j, |H i j| ≤ 1) :
    (H * Hᵀ).det ≤ (Fintype.card σ : ℝ)^r := by
  rw [row_volume]
  have hp : (∏ _i : Fin r, (Fintype.card σ : ℝ)) = (Fintype.card σ : ℝ)^r := by simp
  rw [← hp]
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
  intro i _
  have hq := sq_nonneg ‖gramSchmidt ℝ (rowSpace H) i - rowSpace H i‖
  rw [norm_sub_sq_real, orthogonal_pivot] at hq
  apply le_trans (b := ‖rowSpace H i‖^2) (by linarith)
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _j : σ, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      change H i j ^ 2 ≤ 1
      nlinarith [abs_le.mp (hb i j)]
    _ = _ := by simp

/-- The leading block suffices for positivity, including nonsquare windows. -/
theorem gram_positive_of_minor (H : Matrix (Fin r) σ ℝ) (f : Fin r → σ)
    (hminor : (H.submatrix id f).det ≠ 0) :
    0 < (H * Hᵀ).det := by
  let proj : EuclideanSpace ℝ σ →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi fun j => PiLp.projₗ 2 (fun _ : σ => ℝ) (f j)
  have hi : LinearIndependent ℝ (rowSpace H) :=
    LinearIndependent.of_comp proj (linearIndependent_rows_of_det_ne_zero hminor)
  rw [row_volume]
  exact Finset.prod_pos fun i _ =>
    pow_pos (norm_pos_iff.mpr (gramSchmidt_ne_zero i hi)) _

theorem gram_lower_of_span (H : Matrix (Fin r) σ ℝ) (b : ℝ)
    (hlower : ∀ i : Fin r, ∀ w ∈ Submodule.span ℝ (rowSpace H '' Set.Iio i),
      b^2 ≤ ‖rowSpace H i + w‖^2) :
    (b^2)^r ≤ (H * Hᵀ).det := by
  rw [row_volume]
  have hp : (∏ _i : Fin r, b^2) = (b^2)^r := by simp
  rw [← hp]
  apply Finset.prod_le_prod (fun _ _ => sq_nonneg _)
  intro i _
  simpa only [add_sub_cancel] using hlower i _ (pivot_error_span (rowSpace H) i)

end
end TwoStrips
