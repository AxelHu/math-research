import RotatingProducts.PivotCharts

/-! A decomposable exterior vector indexed by a list of columns of
the first matrix. Its coefficients after any linear action are minors
of the corresponding product. -/

noncomputable section

namespace ExteriorConverse

open RotatingProducts Matrix PivotCharts

variable {K : Type*} [NormedField K] {n : ℕ} {k : Fin n} {C : ℝ}

def column (A : Square K n) (J : Row n (k.val+1)) : Exterior K n k.val :=
  (columns K J).compLinearMap A.vecMulLinear

theorem column_coeff (A T : Square K n) (I J : Row n (k.val+1)) :
    coeff (column A J) T I = ((T * A).submatrix I J).det := rfl

theorem one_bound (K : Type*) [NormedField K] (k : Fin n) :
    MinorBound (1 : Square K n) k 1 := by
  let X : Chart K n :=
    ⟨1,1,1,1,fun _ => 1, one_mul _, one_mul _, one_mul _, one_mul _,
      fun _ => one_ne_zero, fun _ _ _ => le_rfl⟩
  have h := diagonal_bound X k
  simpa [X, Chart.mass, Chart.scale] using h

theorem bounded_minor {T : Square K n} (hc : 0 ≤ C) (ht : BoundedEntries T C)
    (k : Fin n) : MinorBound T k (scaleCost n C) := by
  simpa using (one_bound K k).left zero_le_one hc ht

theorem size_pos {A : Square K n} (ha : A.det ≠ 0) (k : Fin n) :
    0 < exteriorSize A (k.val+1) := by
  obtain ⟨X,rfl,hX⟩ := factorial_chart A ha
  have h := (size_comparison (Nat.cast_nonneg _) hX _ k.isLt).1
  exact pos_of_mul_pos_right ((X.mass_pos _).trans_le h) (sq_nonneg _)

end ExteriorConverse
