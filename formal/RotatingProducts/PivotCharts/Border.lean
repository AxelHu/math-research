import RotatingProducts.PivotCharts.Factors

/-! Border a factorization by one pivot. Two triangular multiplications
are folded into the recursive bases and their inverses. -/

noncomputable section

namespace PivotCharts

open Matrix

variable {K ι : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

namespace Factors

variable (X : Factors K ι) (U : Matrix ι (Fin 1) K) (L : Matrix (Fin 1) ι K) (a : K)

/-- With upper-right column U and lower-left row L, the new top-left
block is the old matrix plus U a L. -/
def border : Factors K (ι ⊕ Fin 1) where
  P := fromBlocks X.P 0 (-(L * X.P)) 1
  P' := fromBlocks X.P' 0 L 1
  Q := fromBlocks X.Q U 0 1
  Q' := fromBlocks X.Q' (-(X.Q' * U)) 0 1
  d := Sum.elim X.d (fun _ => a)
  pp' := by
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.neg_mul, Matrix.mul_assoc, X.pp', add_zero, zero_add,
      neg_add_cancel, fromBlocks_one]
  p'p := by
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      X.p'p, add_zero, zero_add, add_neg_cancel, fromBlocks_one]
  qq' := by
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_neg, ← Matrix.mul_assoc, X.qq', neg_zero, add_zero, zero_add,
      neg_add_cancel, fromBlocks_one]
  q'q := by
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one,
      X.q'q, add_zero, zero_add, add_neg_cancel, fromBlocks_one]

theorem border_matrix :
    (X.border U L a).matrix =
      fromBlocks (X.matrix + U * diagonal (fun _ : Fin 1 => a) * L)
        (U * diagonal (fun _ : Fin 1 => a)) (diagonal (fun _ : Fin 1 => a) * L)
        (diagonal (fun _ : Fin 1 => a)) := by
  unfold border matrix
  dsimp only
  rw [← fromBlocks_diagonal, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
    add_zero, zero_add]

/-- Insert one pivot into a factorization of the Schur complement. -/
theorem schur {D : Matrix ι ι K} {T : Matrix ι (Fin 1) K}
    {B : Matrix (Fin 1) ι K} (he : X.matrix = D - U * B)
    (hT : U * diagonal (fun _ : Fin 1 => a) = T)
    (hB : diagonal (fun _ : Fin 1 => a) * L = B) :
    (X.border U L a).matrix = fromBlocks D T B (diagonal (fun _ => a)) := by
  rw [border_matrix, Matrix.mul_assoc U, hB, hT, he, sub_add_cancel]

end Factors

end PivotCharts
