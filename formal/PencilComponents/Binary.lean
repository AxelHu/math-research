import PencilComponents.Equations
import Mathlib.Algebra.Polynomial.Coeff

/-! Recover the normalized equations from the actual square of a
cubic in one affine chart. The coefficient ring may have nilpotents. -/
noncomputable section
namespace PencilComponents.Cubic
open Polynomial

variable {R : Type*} [CommRing R]

def polynomial (x : Fin 4 → R) : R[X] :=
  C (x 0) + C (x 1)*X + C (x 2)*X^2 + C (x 3)*X^3

def factor (R : Type*) [CommRing R] : Fin 7 → R := ![1,2,1,2,1,2,1]

set_option maxHeartbeats 1000000 in
theorem expansion (x : Fin 4 → R) :
    polynomial x ^ 2 =
      ∑ i : Fin 7, C (factor R i * equations x i) * X^(i.val) := by
  simp [Fin.sum_univ_succ, polynomial, factor, equations, map_ofNat]
  ring

theorem actual_coeff (x : Fin 4 → R) (j : Fin 7) :
    coeff (polynomial x ^ 2) j.val = factor R j * equations x j := by
  rw [expansion, finset_sum_coeff]
  rw [Finset.sum_eq_single j]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro i _ hij
    rw [coeff_C_mul_X_pow, if_neg]
    intro eq
    exact hij (Fin.ext (by omega))
  · simp

theorem square_zero_iff (x : Fin 4 → R) (h2 : IsUnit (2 : R)) :
    polynomial x ^ 2 = 0 ↔ Relations (x 0) (x 1) (x 2) (x 3) := by
  rw [← vanishing]
  constructor
  · intro h i
    have hu : IsUnit (factor R i) := by
      fin_cases i <;> simp [factor, h2]
    apply hu.mul_left_cancel
    rw [mul_zero, ← actual_coeff, h, coeff_zero]
  · intro h
    rw [expansion]
    simp [h]

end PencilComponents.Cubic
