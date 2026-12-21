import PhaseScales.MatrixGauss

/-!
# Quadratic sums of singular symmetric matrices

If the compressed form has full rank, every original vector is congruent
modulo the radical to one from the compression. Averaging over translations
then gives the exact multiplicity without choosing a complementary basis.
-/

namespace PhaseScales

open Matrix Module LinearMap Finset PhaseDetection

variable {F I J : Type*} [Field F] [Fintype I] [Fintype J]

private theorem exists_rep (A : Matrix I I F) (E : Matrix I J F)
    (hr : Fintype.card J = A.rank)
    (hi : Function.Injective (E.transpose * A * E).mulVec) (x : I → F) :
    ∃ y, A *ᵥ (E *ᵥ y) = A *ᵥ x := by
  let L := A.mulVecLin.comp E.mulVecLin
  have hinj : Function.Injective L := by
    intro y z h
    apply hi
    simp only [← mulVec_mulVec]
    exact congrArg E.transpose.mulVec h
  have he : range L = range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq (range_comp_le_range _ _)
    rw [finrank_range_of_inj hinj, Module.finrank_pi]
    exact hr
  have hx : A *ᵥ x ∈ range L := by
    rw [he]
    exact ⟨x, rfl⟩
  exact hx

theorem dot_compress (A : Matrix I I F) (E : Matrix I J F) (y : J → F) :
    (E *ᵥ y) ⬝ᵥ A *ᵥ (E *ᵥ y) = y ⬝ᵥ (E.transpose * A * E) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose]

variable [Fintype F] [DecidableEq F] [DecidableEq I] [DecidableEq J]

omit [DecidableEq F] in
theorem matSum_compress (ψ : AddChar F ℂ) (A : Matrix I I F) (hs : A.IsSymm)
    (E : Matrix I J F) (hr : Fintype.card J = A.rank)
    (hi : Function.Injective (E.transpose * A * E).mulVec) :
    (Fintype.card F : ℂ) ^ Fintype.card J * matSum ψ A =
      (Fintype.card F : ℂ) ^ Fintype.card I * matSum ψ (E.transpose * A * E) := by
  let T (x : I → F) (y : J → F) := ψ ((x + E *ᵥ y) ⬝ᵥ A *ᵥ (x + E *ᵥ y))
  have h₁ (y : J → F) : ∑ x, T x y = matSum ψ A :=
    Equiv.sum_comp (Equiv.addRight (E *ᵥ y)) (fun x => ψ (x ⬝ᵥ A *ᵥ x))
  have h₂ (x : I → F) : ∑ y, T x y = matSum ψ (E.transpose * A * E) := by
    obtain ⟨z, hz⟩ := exists_rep A E hr hi x
    refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun y => ?_
    change ψ _ = ψ ((z + y) ⬝ᵥ (E.transpose * A * E) *ᵥ (z + y))
    rw [← dot_compress]
    have he : A *ᵥ (x + E *ᵥ y) = A *ᵥ (E *ᵥ (z + y)) := by
      rw [mulVec_add, mulVec_add, mulVec_add, hz]
    rw [he, dot_symm hs, he]
  have hz := sum_comm (s := univ) (t := univ) (f := T)
  simp_rw [h₁, h₂] at hz
  simpa only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Nat.cast_pow] using hz.symm

/-- A maximal nonsingular principal minor records the full phase. -/
theorem matSum_principal (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (A : Matrix I I F) (hs : A.IsSymm) (f : J → I) (hr : Fintype.card J = A.rank)
    (hd : (A.submatrix f f).det ≠ 0) :
    (Fintype.card F : ℂ) ^ A.rank * matSum ψ A =
      (Fintype.card F : ℂ) ^ Fintype.card I *
        ((quadraticChar F (A.submatrix f f).det : ℂ) * quadraticSum ψ 1 ^ A.rank) := by
  let E := (1 : Matrix I I F).submatrix (Equiv.refl I) f
  have he : E.transpose * A * E = A.submatrix f f := by
    unfold E
    rw [transpose_submatrix, transpose_one, one_submatrix_mul, mul_submatrix_one]
    rfl
  have hi : Function.Injective (E.transpose * A * E).mulVec := by
    rw [he, mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact hd
  rw [← hr, matSum_compress ψ A hs E hr hi, he, matSum_nonsingular hF hψ _ (hs.submatrix f) hd]

end PhaseScales
