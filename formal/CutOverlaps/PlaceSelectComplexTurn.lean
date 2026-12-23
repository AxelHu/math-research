import CutOverlaps.PlaceSelectComplexMatrix
import CutOverlaps.PlaceSelectComplexSeries

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {X B : Mat} {a b : ℂ}

def up (t : ℂ) (n : ℕ) (X : Mat) : Mat :=
  !![X 0 0, t^n*X 0 1; t⁻¹^n*X 1 0, X 1 1]

def down (t : ℂ) (n : ℕ) (X : Mat) : Mat :=
  !![X 0 0, t⁻¹^n*X 0 1; t^n*X 1 0, X 1 1]

theorem turn_up (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (X : Mat) :
    up (a/b) n X = diag2 a b ^ n * X * (diag2 a b ^ n)⁻¹ := by
  rw [diag_pow,diag_inv _ _ (pow_ne_zero _ ha) (pow_ne_zero _ hb)]
  ext i j
  rw [diag_right,diag_left]
  have p := pow_ne_zero n ha
  have q := pow_ne_zero n hb
  fin_cases i <;> fin_cases j <;> simp [up,div_pow,inv_div] <;> field_simp

theorem turn_down (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (X : Mat) :
    down (a/b) n X = (diag2 a b ^ n)⁻¹ * X * diag2 a b ^ n := by
  rw [diag_pow,diag_inv _ _ (pow_ne_zero _ ha) (pow_ne_zero _ hb)]
  ext i j
  rw [diag_right,diag_left]
  have p := pow_ne_zero n ha
  have q := pow_ne_zero n hb
  fin_cases i <;> fin_cases j <;> simp [down,div_pow,inv_div] <;> field_simp

def fixed (B M : Mat) := M 0 0 * B 0 0 + M 1 1 * B 1 1
def rising (B M : Mat) := M 1 0 * B 0 1
def falling (B M : Mat) := M 0 1 * B 1 0

theorem tr_wave (B M : Mat) (t : ℂ) (n : ℕ) : (M * up t n B).trace =
    wave t (fixed B M) (rising B M) (falling B M) n := by
  rw [trace_fin_two,mul_entry,mul_entry]
  simp [up,wave,fixed,rising,falling]
  ring

end Twist

end CutOverlaps.PlaceSelect
