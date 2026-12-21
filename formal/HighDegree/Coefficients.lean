import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Basic

/-!
# Coefficient certificates for univariate identities

The lists are in ascending order. Padding by zeros is harmless.
Only the final comparison uses the characteristic.
-/

namespace HighDegree.Coefficients

open Polynomial

abbrev Coeffs := List ℕ

def plus : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x+y) :: plus a b

def scale (x : ℕ) (a : Coeffs) : Coeffs := a.map (x * ·)

def times : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | x :: a, b => plus (scale x b) (0 :: times a b)

def deriv : Coeffs → Coeffs
  | [] => []
  | _ :: a => plus a (0 :: deriv a)

def same (p : ℕ) (a b : Coeffs) : Bool :=
  (plus a (scale (p-1) b)).all (fun x => x % p == 0)

variable (K : Type*) [Field K]

noncomputable def poly : Coeffs → K[X]
  | [] => 0
  | n :: a => C (n : K) + X * poly a

theorem poly_plus (a b : Coeffs) : poly K (plus a b) = poly K a + poly K b := by
  induction a generalizing b with
  | nil => simp [plus, poly]
  | cons x a ih =>
    cases b with
    | nil => simp [plus,poly]
    | cons y b =>
      rw [plus,poly,ih,poly,poly,Nat.cast_add,map_add]
      ring

theorem poly_scale (x : ℕ) (a : Coeffs) : poly K (scale x a) = C (x : K) * poly K a := by
  induction a with
  | nil => simp [scale,poly]
  | cons y a ih =>
    change poly K ((x*y) :: scale x a) = _
    rw [poly,ih,poly,Nat.cast_mul,map_mul]
    ring

theorem poly_times (a b : Coeffs) : poly K (times a b) = poly K a * poly K b := by
  induction a with
  | nil => simp [times,poly]
  | cons x a ih =>
    rw [times,poly_plus,poly_scale,poly,ih,poly]
    simp only [Nat.cast_zero,map_zero]
    ring

theorem poly_deriv (a : Coeffs) : poly K (deriv a) = derivative (poly K a) := by
  induction a with
  | nil => simp [deriv,poly]
  | cons x a ih => simp [deriv,poly_plus,poly,ih]

variable {p : ℕ} [CharP K p]

theorem congruent (hp : 0 < p) {a b : Coeffs} (h : same p a b = true) :
    poly K a = poly K b := by
  have zero (w : Coeffs) (hw : w.all (fun x => x % p == 0) = true) : poly K w = 0 := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hw
      have he := (CharP.cast_eq_zero_iff K p x).mpr (Nat.dvd_of_mod_eq_zero hw.1)
      simp [poly,he,ih hw.2]
  have eq := zero _ h
  rw [poly_plus,poly_scale,Nat.cast_sub hp,Nat.cast_one,CharP.cast_eq_zero K p] at eq
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using eq

end HighDegree.Coefficients
