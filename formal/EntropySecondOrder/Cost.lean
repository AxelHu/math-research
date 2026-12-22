import EntropySecondOrder.Levels
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Numerical bound in the first-coordinate estimate

Cubing removes the two fractional powers. There are no numerical
oracles in this estimate.
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace EntropySecondOrder

def exponent := 2 * fixedCost + (5/3)*log 2

theorem fixed_cost_bound : 2 * exp exponent < 60 := by
  by_contra! h
  have hc := pow_le_pow_left₀ (by norm_num) h 3
  have hpow (z : ℝ) (n : ℕ) : exp z ^ n = exp ((n:ℝ)*z) := (exp_nat_mul z n).symm
  have he : (3:ℝ)*exponent =
      6*log (5/3) + 4*log (5/2) + 5*log 2 := by unfold exponent fixedCost; ring
  rw [mul_pow,hpow] at hc
  norm_num only [Nat.cast_ofNat] at hc
  rw [he,exp_add,exp_add] at hc
  have hu (x : ℝ) (hx : 0 < x) (n : ℕ) : exp ((n:ℝ) * log x) = x^n := by
    rw [exp_nat_mul,exp_log hx]
  have ha := hu (5/3) (by norm_num) 6
  have hb := hu (5/2) (by norm_num) 4
  have hd := hu 2 (by norm_num) 5
  norm_num only [Nat.cast_ofNat] at ha hb hd
  rw [ha,hb,hd] at hc
  norm_num at hc

theorem low_minimum {b v Δ : ℝ} (hv : 0 ≤ v) (hb : b ≤ exp 1 * v)
    (hΔ : Δ ≤ 1) (hc : 63*v^2 ≤ Δ) : b ≤ 2/3 := by
  have hv₁ : v ≤ 1/6 := by nlinarith
  linarith only [hv₁,hb,mul_le_mul_of_nonneg_right exp_one_lt_three.le hv]

/-- The entropy dependent term is bounded by a quadratic with negative
leading coefficient. -/
theorem high_cost {l b v Δ : ℝ} (hv : 0 < v) (hb : b ≤ exp 1 * v)
    (hc : 63*v^2 ≤ Δ)
    (hl : l ≤ fixedCost + 2/3 * b - 5/3 * Δ + (5/6)*log 2*(1-Δ)) :
    2 * exp (2*l) < 63 := by
  have hq : 2*l ≤ exponent + 1/48 := by
    have hd := (show 0 ≤ 63*v^2 from mul_nonneg (by norm_num) (sq_nonneg _)).trans hc
    have hn := mul_nonneg (log_pos (by norm_num : (1:ℝ) < 2)).le hd
    have hu := hb.trans (mul_le_mul_of_nonneg_right exp_one_lt_three.le hv.le)
    unfold exponent
    linarith only [hl,hn,hc,hu,sq_nonneg (v-1/96),sq_nonneg v]
  have hp := exp_bound_div_one_sub_of_interval
    (show (0:ℝ) ≤ 1/48 by norm_num) (by norm_num)
  calc
    _ ≤ 2 * exp (exponent + 1/48) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq) (by norm_num)
    _ = 2 * exp exponent * exp (1/48) := by rw [exp_add,mul_assoc]
    _ ≤ 60 * (1 / (1 - 1/48)) := mul_le_mul fixed_cost_bound.le hp
      (exp_pos _).le (by norm_num)
    _ < 63 := by norm_num

end EntropySecondOrder
