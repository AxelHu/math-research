import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A skew matrix from a conditionally negative quadratic form

For even order, the condition on the zero-sum hyperplane makes the skew
matrix nonsingular. The proof uses one extra row and column and the
vanishing of an odd skew determinant. For the geometric application we
compute the quadratic form of the squared distances with a positive
off-diagonal increment.
-/

noncomputable section

open Matrix Finset

namespace TrigonometricGaps.SkewDistance

variable {ι : Type*} {A D : Matrix ι ι ℝ}

/-- Add the column of ones, the opposite row and a zero corner. -/
private def border (A : Matrix ι ι ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | some r, some s => A r s
    | some _, none => 1
    | none, some _ => -1
    | none, none => 0

private theorem border_skew (hA : Aᵀ = -A) : (border A)ᵀ = -border A := by
  ext i j
  cases i <;> cases j <;> simp [border]
  exact congrFun (congrFun hA _) _

variable [Fintype ι]

/-- Strict negativity is required only for nonzero real vectors of sum zero. -/
def NegativeOnZeroSum (D : Matrix ι ι ℝ) : Prop :=
  ∀ c : ι → ℝ, (∑ i, c i) = 0 → c ≠ 0 → c ⬝ᵥ (D *ᵥ c) < 0

private theorem left_kernel {c : ι → ℝ} (hA : Aᵀ = -A) (hc : A *ᵥ c = 0) :
    c ᵥ* A = 0 := by
  have he := vecMul_transpose A c
  rwa [hA, vecMul_neg, hc, neg_eq_zero] at he

/-- The entry identity means D is the commutator of A with the diagonal
matrix of x. Its quadratic form vanishes on the kernel of A. -/
theorem kernel_form_zero (x : ι → ℝ) (hA : Aᵀ = -A)
    (hD : ∀ i j, D i j = (x j - x i) * A i j)
    {c : ι → ℝ} (hc : A *ᵥ c = 0) : c ⬝ᵥ (D *ᵥ c) = 0 := by
  classical
  have he : D = A * diagonal x - diagonal x * A := by
    ext i j
    rw [hD, sub_apply, mul_diagonal, diagonal_mul]
    ring
  rw [he, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, mulVec_zero, sub_zero,
    dotProduct_mulVec, left_kernel hA hc, zero_dotProduct]

theorem kernel_sum_ne_zero (x : ι → ℝ) (hA : Aᵀ = -A)
    (hD : ∀ i j, D i j = (x j - x i) * A i j) (hneg : NegativeOnZeroSum D)
    {c : ι → ℝ} (hc : A *ᵥ c = 0) (hne : c ≠ 0) : (∑ i, c i) ≠ 0 := by
  intro hsum
  exact (hneg c hsum hne).ne (kernel_form_zero x hA hD hc)

private theorem bordered_kernel (heven : Even (Fintype.card ι)) (hA : Aᵀ = -A) :
    ∃ (b : ι → ℝ) (t : ℝ), (b ≠ 0 ∨ t ≠ 0) ∧ (∑ i, b i) = 0 ∧
      ∀ i, (A *ᵥ b) i = -t := by
  classical
  have hodd : Odd (Fintype.card (Option ι)) := by rw [Fintype.card_option]; exact heven.add_one
  have hd : (border A).det = 0 := by
    have he := det_transpose (border A)
    rw [border_skew hA, det_neg, hodd.neg_one_pow] at he
    linarith
  obtain ⟨v, hne, hv⟩ := exists_mulVec_eq_zero_iff.mpr hd
  refine ⟨fun i => v (some i), v none, ?_, ?_, ?_⟩
  · by_contra! hz
    apply hne
    funext i
    cases i with
    | none => exact hz.2
    | some j => exact congrFun hz.1 j
  · have hs := congrFun hv none
    simpa [mulVec, dotProduct, Fintype.sum_option, border] using hs
  · intro i
    have hi := congrFun hv (some i)
    simp [mulVec, dotProduct, Fintype.sum_option, border] at hi
    simp only [mulVec, dotProduct]
    linarith

variable [DecidableEq ι]

/-- An even skew matrix is nonsingular if its diagonal commutator is
strictly negative on the zero-sum hyperplane. The empty order is allowed. -/
theorem det_ne_zero (x : ι → ℝ) (heven : Even (Fintype.card ι)) (hA : Aᵀ = -A)
    (hD : ∀ i j, D i j = (x j - x i) * A i j) (hneg : NegativeOnZeroSum D) :
    A.det ≠ 0 := by
  intro hd
  obtain ⟨c, hne, hc⟩ := exists_mulVec_eq_zero_iff.mpr hd
  have hsum := kernel_sum_ne_zero x hA hD hneg hc hne
  obtain ⟨b, t, hbt, hzero, hb⟩ := bordered_kernel heven hA
  have hdot : c ⬝ᵥ (A *ᵥ b) = 0 := by
    rw [dotProduct_mulVec, left_kernel hA hc, zero_dotProduct]
  rw [funext hb, dotProduct, ← sum_mul] at hdot
  have ht : t = 0 := neg_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left hsum)
  have hker : A *ᵥ b = 0 := by funext i; rw [hb, ht, neg_zero, Pi.zero_apply]
  exact kernel_sum_ne_zero x hA hD hneg hker (hbt.resolve_right (not_not.mpr ht)) hzero

theorem isUnit_of_negative (x : ι → ℝ) (heven : Even (Fintype.card ι)) (hA : Aᵀ = -A)
    (hD : ∀ i j, D i j = (x j - x i) * A i j) (hneg : NegativeOnZeroSum D) :
    IsUnit A :=
  (isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr (det_ne_zero x heven hA hD hneg))

section Distances

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared distances with the same positive increment off the diagonal. -/
def distances (v : ι → E) (ρ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then 0 else ‖v i - v j‖ ^ 2 + ρ

private theorem distance_row (v : ι → E) (ρ : ℝ) {c : ι → ℝ}
    (hs : (∑ i, c i) = 0) (i : ι) :
    (distances v ρ *ᵥ c) i = (∑ j, ‖v j‖ ^ 2 * c j) -
      2 * inner ℝ (v i) (∑ j, c j • v j) - ρ * c i := by
  have hterm (j : ι) :
      distances v ρ i j * c j = (‖v i‖ ^ 2 + ρ) * c j + ‖v j‖ ^ 2 * c j -
        2 * inner ℝ (v i) (c j • v j) - (if j = i then ρ * c i else 0) := by
    by_cases he : j = i
    · subst j
      simp only [distances, of_apply, if_true, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    · simp only [distances, of_apply, if_neg (Ne.symm he), if_neg he, norm_sub_sq_real,
        real_inner_smul_right]
      ring
  simp only [mulVec, dotProduct, hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    hs, mul_zero, zero_add, inner_sum, sum_ite_eq', mem_univ, if_true]

/-- The exact quadratic form on the zero-sum hyperplane. No independence
of the vectors or dimension restriction on the ambient space is needed. -/
theorem distance_form (v : ι → E) (ρ : ℝ) {c : ι → ℝ} (hs : (∑ i, c i) = 0) :
    c ⬝ᵥ (distances v ρ *ᵥ c) =
      -2 * ‖∑ i, c i • v i‖ ^ 2 - ρ * ∑ i, (c i) ^ 2 := by
  have hterm (i : ι) :
      c i * (distances v ρ *ᵥ c) i = c i * (∑ j, ‖v j‖ ^ 2 * c j) -
        2 * inner ℝ (c i • v i) (∑ j, c j • v j) - ρ * (c i) ^ 2 := by
    rw [distance_row v ρ hs, real_inner_smul_left]
    ring
  simp only [dotProduct, hterm, sum_sub_distrib]
  rw [← sum_mul, hs, zero_mul, ← mul_sum, ← mul_sum, ← sum_inner,
    real_inner_self_eq_norm_sq]
  ring

theorem distances_negative (v : ι → E) {ρ : ℝ} (hρ : 0 < ρ) :
    NegativeOnZeroSum (distances v ρ) := by
  intro c hs hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hsq : 0 < ∑ j, (c j) ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩
  rw [distance_form v ρ hs]
  linarith [sq_nonneg ‖∑ i, c i • v i‖, mul_pos hρ hsq]

/-- The skew quotient of the perturbed distances. Its diagonal is zero. -/
def quotient (x : ι → ℝ) (v : ι → E) (ρ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => distances v ρ i j / (x j - x i)

omit [Fintype ι] [InnerProductSpace ℝ E] in
theorem quotient_skew (x : ι → ℝ) (v : ι → E) (ρ : ℝ) :
    (quotient x v ρ)ᵀ = -quotient x v ρ := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [quotient, distances]
  · simp only [transpose_apply, neg_apply, quotient, distances, of_apply,
      if_neg he, if_neg (Ne.symm he)]
    rw [norm_sub_rev (v j) (v i), ← neg_sub (x j) (x i), div_neg]

/-- In particular, distinct real abscissae suffice. Their order and the
configuration of the vectors play no role in invertibility. -/
theorem isUnit_quotient {x : ι → ℝ} (v : ι → E) {ρ : ℝ}
    (heven : Even (Fintype.card ι)) (hx : Function.Injective x) (hρ : 0 < ρ) :
    IsUnit (quotient x v ρ) := by
  refine isUnit_of_negative x heven (quotient_skew x v ρ) ?_ (distances_negative v hρ)
  intro i j
  by_cases he : i = j
  · subst j
    simp [distances]
  · have hne := sub_ne_zero.mpr (hx.ne (Ne.symm he))
    rw [quotient, of_apply, mul_div_cancel₀ _ hne]

end Distances

end TrigonometricGaps.SkewDistance
