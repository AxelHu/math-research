import PhaseScales.BorderedMatrix

/-!
# A principal minor realizing the rank of a symmetric matrix

The argument uses only column independence. It works in arbitrary
characteristic and includes the rank-zero case.
-/

namespace PhaseScales

open LinearMap Module Matrix

universe u

variable {K J : Type*} {I : Type u} [Field K] [Fintype I]

theorem minor_rank_le [Fintype J] (A : Matrix I I K) (f g : J → I) :
    (A.submatrix f g).rank ≤ A.rank := by
  let B := A.submatrix f (Equiv.refl I)
  have h := rank_submatrix_le g (Equiv.refl J) B.transpose
  rw [rank_transpose, ← rank_transpose (B.transpose.submatrix g (Equiv.refl J))] at h
  exact h.trans (rank_submatrix_le f (Equiv.refl I) A)

theorem minor_size_le [Fintype J] [DecidableEq J] (A : Matrix I I K) (f g : J → I)
    (h : (A.submatrix f g).det ≠ 0) : Fintype.card J ≤ A.rank := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  rw [← rank_of_isUnit _ hu]
  exact minor_rank_le A f g

omit [Fintype I] in
/-- For a symmetric matrix, a basis of columns picks out a nondegenerate
principal submatrix. -/
theorem principal_nonsingular [Fintype J] [DecidableEq J] (A : Matrix I I K)
    (hs : A.IsSymm) (f : J → I)
    (he : Submodule.span K (Set.range (A.col ∘ f)) = Submodule.span K (Set.range A.col))
    (hi : LinearIndependent K (A.col ∘ f)) :
    (A.submatrix f f).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
    mulVec_injective_iff, Fintype.linearIndependent_iff]
  intro v hv
  apply Fintype.linearIndependent_iff.mp hi v
  let ℓ := (dotDual K J v).comp (LinearMap.funLeft K K f)
  have hℓ : ∀ r, ℓ (A.col r) = ∑ j, v j * A r (f j) := by
    intro r
    change dotDual K J v (A.col r ∘ f) = _
    rw [dotDual_apply, dotProduct_comm]
    exact Finset.sum_congr rfl fun j _ => congrArg (v j * ·) (hs.apply r (f j))
  have hz : Submodule.span K (Set.range (A.col ∘ f)) ≤ ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, mem_ker, Function.comp_apply, hℓ]
    have hvj := congrFun hv j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      submatrix_apply, Pi.zero_apply] using hvj
  rw [he] at hz
  ext r
  have hr : ℓ (A.col r) = 0 :=
    mem_ker.mp (hz (Submodule.subset_span (Set.mem_range_self r)))
  rw [hℓ] at hr
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Matrix.col_apply, Pi.zero_apply] using hr

/-- Existence with an injective row map, useful for integral height estimates. -/
theorem exists_max_principal (A : Matrix I I K) (hs : A.IsSymm) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (f : J → I),
      Function.Injective f ∧ Fintype.card J = A.rank ∧ (A.submatrix f f).det ≠ 0 := by
  classical
  obtain ⟨J, f, hf, he, hi⟩ := exists_linearIndependent' K A.col
  letI : Finite J := hi.finite
  letI := Fintype.ofFinite J
  refine ⟨J, inferInstance, inferInstance, f, hf, ?_, principal_nonsingular A hs f he hi⟩
  rw [rank_eq_finrank_span_cols, ← he, finrank_span_eq_card hi]

end PhaseScales
