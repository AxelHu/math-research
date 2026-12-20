import EvenCotangentTop.Packed
import EvenCotangentTop.SevenRows
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! A proof of determinant one for the specified minor over F₇.
The matrices are obtained from kernel-checked arithmetic, with no appeal
to compilation or to an external linear algebra oracle. -/
open Finset

namespace EvenCotangentTop.Seven

abbrev Square := Matrix (Fin 48) (Fin 48) (ZMod 7)

def matrix (X : Rows) : Square := fun i j => (digit (X i.val) j.val : ZMod 7)

/-- Directly from the five equations, including the final column selection. -/
def sevenMinor : Square := fun i j => (digit (raw i.val) (column j.val) : ZMod 7)

theorem selected : sevenMinor = matrix minorRows := by
  ext i j
  change (digit (raw i.val) (column j.val) : ZMod 7) = (digit (minorRows i.val) j.val : ZMod 7)
  rw [row_entry i.isLt j.isLt, ZMod.natCast_mod]

theorem product_entry (X Y : Rows) (i j : Fin 48) :
    (matrix X * matrix Y) i j =
      (((∑ k ∈ range 48, digit (X i.val) k * digit (Y k) j.val) % 7 : Nat) : ZMod 7) := by
  rw [Matrix.mul_apply, ZMod.natCast_mod, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  rw [Nat.cast_mul]
  rfl

theorem factor :
    matrix preRows * matrix minorRows = matrix lowerRows * matrix upperRows := by
  ext i j
  rw [product_entry, product_entry, congruent i.isLt j.isLt]

theorem triangular_above {i k : Nat} (hi : i < 48) (hk : k < i) :
    digit (preRows i) k = 0 ∧ digit (upperRows i) k = 0 := by
  have row := (every_iff _ _).mp triangular i hi
  unfold triangularTest at row
  rw [Bool.and_eq_true] at row
  have pair := (every_iff _ _).mp row.1 k hk
  simpa using pair

theorem triangular_below {i k : Nat} (hi : i < 48) (hk : k < 48) (h : i < k) :
    digit (lowerRows i) k = 0 := by
  have row := (every_iff _ _).mp triangular i hi
  unfold triangularTest at row
  rw [Bool.and_eq_true] at row
  have pair := (every_iff _ _).mp row.2 k hk
  simpa [Nat.not_le.mpr h] using pair

theorem diagonal_formula (X : Rows) (n : Nat) :
    (diagonal X n : ZMod 7) = ∏ i ∈ range n, (digit (X i) i : ZMod 7) := by
  induction n with
  | zero => simp [diagonal]
  | succ n ih =>
    rw [diagonal, ZMod.natCast_mod, Nat.cast_mul, ih, prod_range_succ]

theorem diagonal_one {X : Rows} (h : diagonal X 48 = 1) :
    ∏ i, matrix X i i = 1 := by
  have he := diagonal_formula X 48
  rw [h, Nat.cast_one, ← Fin.prod_univ_eq_prod_range] at he
  exact he.symm

theorem pre_det : (matrix preRows).det = 1 := by
  have h : (matrix preRows).BlockTriangular id := by
    intro i k hk
    change (digit (preRows i.val) k.val : ZMod 7) = 0
    change k.val < i.val at hk
    rw [(triangular_above i.isLt hk).1, Nat.cast_zero]
  exact (Matrix.det_of_upperTriangular h).trans (diagonal_one diagonalCheck.1)

theorem upper_det : (matrix upperRows).det = 1 := by
  have h : (matrix upperRows).BlockTriangular id := by
    intro i k hk
    change (digit (upperRows i.val) k.val : ZMod 7) = 0
    change k.val < i.val at hk
    rw [(triangular_above i.isLt hk).2, Nat.cast_zero]
  exact (Matrix.det_of_upperTriangular h).trans (diagonal_one diagonalCheck.2.2)

theorem lower_det : (matrix lowerRows).det = 1 := by
  have h : (matrix lowerRows).BlockTriangular OrderDual.toDual := by
    intro i k hk
    change (digit (lowerRows i.val) k.val : ZMod 7) = 0
    rw [triangular_below i.isLt k.isLt hk, Nat.cast_zero]
  exact (Matrix.det_of_lowerTriangular _ h).trans (diagonal_one diagonalCheck.2.1)

/-- The 48 by 48 interpolation minor from Section 4 has determinant one. -/
theorem seven_determinant : sevenMinor.det = 1 := by
  have h := congrArg Matrix.det factor
  rw [Matrix.det_mul, Matrix.det_mul, pre_det, lower_det, upper_det, one_mul, one_mul] at h
  rw [selected]
  exact h

end EvenCotangentTop.Seven
