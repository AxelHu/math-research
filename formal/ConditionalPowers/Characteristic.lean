import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The uniform near-zero Fourier bound for a single increment. -/
namespace ConditionalPowers
open Finset Real
variable {ι : Type*} [Fintype ι]

theorem spread_second (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (r : ℝ) (hr : 0 ≤ r)
    (hs : 1/4 ≤ ∑ i, if r ≤ |x i| then p i else 0) :
    r^2 / 4 ≤ ∑ i, p i * x i ^ 2 := by
  calc
    _ = 1/4 * r^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (sq_nonneg r)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_left₀ hr h 2) (hp i)
      · rw [zero_mul]
        exact mul_nonneg (hp i) (sq_nonneg _)

theorem pair_variance (p x : ι → ℝ) (h1 : ∑ i, p i = 1) (hm : ∑ i, p i * x i = 0) :
    ∑ i, ∑ j, p i * p j * (x i - x j)^2 = 2 * ∑ i, p i * x i^2 := by
  calc
    _ = ∑ i, (p i * x i^2 * ∑ j, p j) + ∑ i, (p i * ∑ j, p j * x j ^2)
        - ∑ i, (2 * p i * x i * ∑ j, p j * x j) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [h1, hm, mul_one, mul_zero, sum_const_zero, sub_zero]
      rw [← sum_mul, h1]
      ring

theorem square_characteristic (p x : ι → ℝ) :
    ‖∑ i, (p i : ℂ) * Complex.exp ((x i : ℂ) * Complex.I)‖^2 =
      ∑ i, ∑ j, p i * p j * cos (x i - x j) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [Real.cos_sub]; ring

theorem gaussian_characteristic (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (hm : ∑ i, p i * x i = 0)
    (hd : ∀ i j, |x i - x j| ≤ π) :
    ‖∑ i, (p i : ℂ) * Complex.exp ((x i : ℂ) * Complex.I)‖^2 ≤
      Real.exp (-(4 / π^2) * ∑ i, p i * x i^2) := by
  rw [square_characteristic]
  calc
    _ ≤ ∑ i, ∑ j, (p i * p j - (2 / π^2) * (p i * p j * (x i - x j)^2)) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hc := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_mul_cos_sq (hd i j))
        (mul_nonneg (hp i) (hp j))
      linarith
    _ = -(4 / π^2) * (∑ i, p i * x i^2) + 1 := by
      simp only [sum_sub_distrib, ← mul_sum, h1, mul_one]
      rw [pair_variance p x h1 hm]
      ring
    _ ≤ _ := Real.add_one_le_exp _

end ConditionalPowers
