module
public import CommutingLifts.GraphicCutsDefect
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Formal translation degrees in a sum of directions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

open Polynomial

namespace Shift

variable {R : Type*} [CommRing R]

def turn : R[X][X] →+* R[X][X] := eval₂RingHom (mapRingHom C) (C X)

@[simp] theorem turn_C (p : R[X]) : turn (C p) = p.map C := by
  change eval₂ (mapRingHom C) (C X) (C p) = _
  rw [eval₂_C]
  rfl

@[simp] theorem turn_X : turn (X : R[X][X]) = C X := by
  change eval₂ (mapRingHom C) (C X) X = _
  rw [eval₂_X]

theorem turn_coeff (p : R[X][X]) (i j : ℕ) :
    ((turn p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
  | monomial a f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial b c =>
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
      simp only [_root_.map_mul turn, turn_C, _root_.map_pow turn, turn_X, Polynomial.map_mul, map_C,
        Polynomial.map_pow, map_X]
      rw [← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul]
      simp only [coeff_C_mul, coeff_X_pow]
      split_ifs <;> simp [*]

variable {I K : Type*} [CommRing K]

abbrev Forms (I K : Type*) [CommRing K] := MvPolynomial I K

def move (v : I → K) : Forms I K →+* (Forms I K)[X] :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X)

@[simp] theorem move_C (v : I → K) (r : K) :
    move v (MvPolynomial.C r) = C (MvPolynomial.C r) := by
  simp [move]

@[simp] theorem move_X (v : I → K) (i : I) :
    move v (MvPolynomial.X i) = C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X := by
  simp [move]

theorem commute (u v : I → K) (f : Forms I K) :
    turn ((move u f).map (move v)) = (move v f).map (move u) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
  | mul_X f i hf =>
    rw [_root_.map_mul, Polynomial.map_mul, _root_.map_mul, hf]
    rw [_root_.map_mul (move v), Polynomial.map_mul]
    simp only [move_X, Polynomial.map_add, Polynomial.map_mul, map_X, map_C, move_C,
      _root_.map_mul, _root_.map_add, turn_C, turn_X]
    ring

theorem diagonal (u v : I → K) (f : Forms I K) :
    move (u+v) f = eval₂ (move v) X (move u f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    rw [_root_.map_mul, _root_.map_mul (move u), eval₂_mul, hf]
    simp only [move_X, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, move_C, Pi.add_apply, _root_.map_add]
    ring

def deg (v : I → K) (f : Forms I K) := (move v f).natDegree

theorem deg_coeff (u v : I → K) (f : Forms I K) (i : ℕ) :
    deg v ((move u f).coeff i) ≤ deg v f := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [← coeff_map, ← turn_coeff, commute, coeff_map,
    coeff_eq_zero_of_natDegree_lt hj, map_zero, coeff_zero]

theorem deg_add (u v : I → K) (f : Forms I K) :
    deg (u+v) f ≤ deg u f + deg v f := by
  unfold deg
  rw [diagonal, eval₂_eq_sum_range]
  apply le_trans (natDegree_sum_le _ _)
  apply Finset.sup_le
  intro i hi
  apply natDegree_mul_le.trans
  rw [add_comm]
  exact Nat.add_le_add ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ (mem_range.mp hi)))
    (deg_coeff u v f i)

end Shift

end GraphicCuts

end
end CommutingLifts
