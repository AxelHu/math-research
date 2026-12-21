import CircleLists.Ordered.BoxesSmall

/-! One-sided comparison of the shifted radial weights after squaring and integrating. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open scoped InnerProductSpace
open ContinuousLinearMap

namespace Hilbert

open MeasureTheory

def shiftFactor (h : ℝ) := 2*(1+h^2)

theorem shift_one (h : ℝ) : 1 ≤ shiftFactor h := by
  unfold shiftFactor
  nlinarith [sq_nonneg h]

def lorentz (u : ℝ) := 1/(1+u^2)

theorem shifted_weight (u a h : ℝ) (ha : |a| ≤ |h|) :
    lorentz (u-a) ≤ shiftFactor h * lorentz u := by
  have hs := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs,sq_abs] at hs
  unfold shiftFactor lorentz
  rw [←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hs,sq_nonneg (u - 2*a),sq_nonneg (h*(u-a))]

theorem lorentz_int (m : Measure ℝ) [IsFiniteMeasure m] (a : ℝ) :
    Integrable (fun u => lorentz (u-a)) m := by
  refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun u => ?_)
  · have hc : Continuous (fun u => lorentz (u-a)) := by
      unfold lorentz
      exact continuous_const.div (by fun_prop) (fun _ => by positivity)
    exact hc.aestronglyMeasurable
  · unfold lorentz
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [sq_nonneg (u-a)]) (by positivity)

theorem shifted_integral (m : Measure ℝ) [IsFiniteMeasure m] (a h : ℝ) (ha : |a| ≤ |h|) :
    (∫ u, lorentz (u-a) ∂m) ≤ shiftFactor h * ∫ u, lorentz u ∂m := by
  have ht : Integrable lorentz m := by simpa using lorentz_int m 0
  rw [←integral_const_mul]
  exact integral_mono (lorentz_int m a) (ht.const_mul _) (fun u => shifted_weight u a h ha)

end Hilbert

end CircleLists.Ordered
