import RotatingProducts.Chart
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-! Unsorted diagonal factorizations on arbitrary finite index sets.
The row and column permutations can be chosen independently. -/

noncomputable section

namespace PivotCharts

open Matrix

variable {K ι κ : Type*} [NormedField K]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A diagonal factorization, permitting zero diagonal entries. -/
structure Factors (K ι : Type*) [NormedField K] [Fintype ι] [DecidableEq ι] where
  P : Matrix ι ι K
  P' : Matrix ι ι K
  Q : Matrix ι ι K
  Q' : Matrix ι ι K
  d : ι → K
  pp' : P * P' = 1
  p'p : P' * P = 1
  qq' : Q * Q' = 1
  q'q : Q' * Q = 1

namespace Factors

variable (X : Factors K ι)

def matrix : Matrix ι ι K := X.Q * diagonal X.d * X.P'

structure Bounded (b : ℝ) : Prop where
  P : ∀ i j, ‖X.P i j‖ ≤ b
  P' : ∀ i j, ‖X.P' i j‖ ≤ b
  Q : ∀ i j, ‖X.Q i j‖ ≤ b
  Q' : ∀ i j, ‖X.Q' i j‖ ≤ b

def permute (r c p : κ ≃ ι) : Factors K κ where
  P := X.P.submatrix c p
  P' := X.P'.submatrix p c
  Q := X.Q.submatrix r p
  Q' := X.Q'.submatrix p r
  d := X.d ∘ p
  pp' := by rw [submatrix_mul_equiv, X.pp', submatrix_one_equiv]
  p'p := by rw [submatrix_mul_equiv, X.p'p, submatrix_one_equiv]
  qq' := by rw [submatrix_mul_equiv, X.qq', submatrix_one_equiv]
  q'q := by rw [submatrix_mul_equiv, X.q'q, submatrix_one_equiv]

theorem permute_matrix (r c p : κ ≃ ι) :
    (X.permute r c p).matrix = X.matrix.submatrix r c := by
  unfold matrix permute
  dsimp only
  rw [← submatrix_diagonal_equiv, submatrix_mul_equiv, submatrix_mul_equiv]

theorem permute_bound {b : ℝ} (h : X.Bounded b) (r c p : κ ≃ ι) :
    (X.permute r c p).Bounded b := by
  exact ⟨fun i j => h.P _ _, fun i j => h.P' _ _, fun i j => h.Q _ _, fun i j => h.Q' _ _⟩

theorem nonzero (h : X.matrix.det ≠ 0) (i : ι) : X.d i ≠ 0 := by
  intro hi
  apply h
  rw [matrix, det_mul, det_mul, det_diagonal,
    Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul]

def empty : Factors K ι where
  P := 1
  P' := 1
  Q := 1
  Q' := 1
  d := fun _ => 0
  pp' := Matrix.one_mul _
  p'p := Matrix.one_mul _
  qq' := Matrix.one_mul _
  q'q := Matrix.one_mul _

theorem empty_matrix : (empty : Factors K ι).matrix = 0 := by
  simp [matrix, empty]

theorem empty_bound {b : ℝ} (hb : 1 ≤ b) : (empty : Factors K ι).Bounded b := by
  have h (i j : ι) : ‖(1 : Matrix ι ι K) i j‖ ≤ b := by
    rw [Matrix.one_apply]
    split
    · simpa using hb
    · simpa using (zero_le_one.trans hb)
  exact ⟨h, h, h, h⟩

end Factors

/-- Undo arbitrary independent row and column permutations. -/
theorem undo_permutation (A : Matrix ι ι K) (r c : κ ≃ ι)
    (X : Factors K κ) {b : ℝ} (hX : X.Bounded b)
    (he : X.matrix = A.submatrix r c) :
    ∃ Y : Factors K ι, Y.Bounded b ∧ Y.matrix = A := by
  refine ⟨X.permute r.symm c.symm r.symm, X.permute_bound hX _ _ _, ?_⟩
  rw [Factors.permute_matrix, he, submatrix_submatrix]
  simp

end PivotCharts
