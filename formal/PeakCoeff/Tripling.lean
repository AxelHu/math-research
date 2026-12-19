import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The alternating endpoint constants for equal weights in base three:
a finite-horizon bound, with a single initial point sharp for all horizons. -/

namespace PeakCoeff

open Real Finset

theorem sine_calibration (x : ℝ) :
    2*sin x ≤ √2 + (sin x - sin (3*x))/2 := by
  rw [sin_three_mul]
  have hh : (√2)^2 = 2 := by rw [sq_sqrt (by norm_num)]
  have hp : 1 ≤ √2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hu : 0 ≤ sin x + √2 := by linarith [neg_one_le_sin x]
  have h := mul_nonneg (sq_nonneg (sin x-√2/2)) hu
  linarith only [h, congrArg (fun y : ℝ => y * sin x) hh,
    congrArg (fun y : ℝ => y * √2) hh]

theorem odd_horizon (x : ℝ) (n : ℕ) :
    ∑ j ∈ range n, 2*sin (3^j*x) ≤ (n:ℝ)*√2 + (sin x - sin (3^n*x))/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ',mul_assoc (3:ℝ)]
    linarith only [ih,sine_calibration (3^n*x)]

theorem sine_cycle (j : ℕ) :
    sin (3^j*(π/4)) = √2/2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,sin_three_mul,ih]
    have hh : (√2)^2 = 2 := by rw [sq_sqrt (by norm_num)]
    linarith only [congrArg (fun y : ℝ => y * √2) hh]

theorem odd_sharp (n : ℕ) :
    ∑ j ∈ range n, 2*sin (3^j*(π/4)) = (n:ℝ)*√2 := by
  simp_rw [sine_cycle]
  rw [sum_const, card_range,nsmul_eq_mul]
  ring

theorem even_sharp (n : ℕ) :
    (∀ x : ℝ, ∑ j ∈ range n, 2*cos (3^j*x) ≤ (n:ℝ)*2) ∧
      ∑ j ∈ range n, 2*cos (3^j*(0:ℝ)) = (n:ℝ)*2 := by
  constructor
  · intro x
    calc
      _ ≤ ∑ _j ∈ range n, (2:ℝ) :=
        sum_le_sum fun j _ => by linarith only [cos_le_one (3^j*x)]
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  · simp

end PeakCoeff
