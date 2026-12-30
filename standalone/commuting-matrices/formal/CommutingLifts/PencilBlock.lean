module
public import CommutingLifts.PencilMinor
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# An integral Schur determinant identity
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Clearing a common denominator in a bordered matrix. No localization. -/
theorem border_identity (P : Matrix ι ι R) (A : Matrix κ ι R) (B : Matrix ι κ R)
    (E : Matrix κ κ R) :
    P.det * (A * P.adjugate * B + P.det • E).det =
    P.det ^ Fintype.card κ * (fromBlocks P B (-A) E).det := by
  let D : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
    fromBlocks 1 (-(P.adjugate * B)) 0 (P.det • (1 : Matrix κ κ R))
  have hd : D.det = P.det ^ Fintype.card κ := by
    dsimp only [D]
    rw [det_fromBlocks_zero₂₁, det_one, det_smul, det_one, mul_one, one_mul]
  have h : fromBlocks P B (-A) E * D =
      fromBlocks P 0 (-A) (A * P.adjugate * B + P.det • E) := by
    dsimp only [D]
    rw [fromBlocks_multiply, Matrix.mul_neg, ← Matrix.mul_assoc, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one B, neg_add_cancel,
      Matrix.mul_smul]
    simp [Matrix.mul_assoc]
  have h' := congrArg Matrix.det h
  rw [det_mul, hd, det_fromBlocks_zero₁₂, mul_comm] at h'
  exact h'.symm

theorem border_dvd (P : Matrix ι ι R) (A : Matrix κ ι R) (B : Matrix ι κ R)
    (E : Matrix κ κ R) (h : IsLeftRegular P.det) :
    P.det ^ (Fintype.card κ - 1) ∣ (A * P.adjugate * B + P.det • E).det := by
  by_cases hk : Fintype.card κ = 0
  · simp [hk]
  refine ⟨(fromBlocks P B (-A) E).det, h ?_⟩
  change P.det * _ = P.det * (_ * _)
  rw [border_identity, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card κ)]

end Plane

end
end CommutingLifts
