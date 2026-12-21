import CircleLists.Ordered.Multiplier

/-! A local frequency ratio of modulus at most one gives a bounded logarithmic derivative. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

def window (a t : ℝ) : Factor where
  value u := weight (a*t-u)
  measurable := by
    unfold weight bracket
    fun_prop
  cap := 1
  nonneg := zero_le_one
  bound u := by
    rw [abs_of_nonneg (weight_nn _)]
    exact weight_le _

def speed (a t : ℝ) : Factor where
  value u := a * slope (a*t-u)
  measurable := by
    unfold slope
    fun_prop
  cap := |a|/2
  nonneg := by positivity
  bound u := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (slope_bound _) (abs_nonneg a)).trans (by linarith)

theorem window_error {a : ℝ} (ha : |a| ≤ 1) (t h u : ℝ) :
    |(window a (t+h)).value u - (window a t).value u -
     h*((speed a t).value u * (window a t).value u)| ≤ h^2 := by
  change |weight (a*(t+h)-u) - weight (a*t-u) -
    h*(a*slope (a*t-u)*weight (a*t-u))| ≤ _
  rw [show a*(t+h)-u = a*t-u+a*h by ring,
    show h*(a*slope (a*t-u)*weight (a*t-u)) =
      a*h*(slope (a*t-u)*weight (a*t-u)) by ring]
  apply (weight_remainder _ _).trans
  apply (mul_le_of_le_one_right (sq_nonneg _) (weight_le _)).trans
  rw [mul_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs,one_pow] at hh
  exact mul_le_of_le_one_left (sq_nonneg _) hh

end Radial

end CircleLists.Ordered
