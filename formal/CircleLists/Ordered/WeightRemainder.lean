import CircleLists.Ordered.Bracket

/-! A uniform relative second-order bound by an exact pair of signed squares. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

theorem weight_identity (x h : ℝ) :
    weight (x+h) - weight x - h*(slope x * weight x) =
      (((bracket (x+h)-bracket x)^2-h^2)/(2*bracket x^2) +
        (bracket (x+h)-bracket x)^2/(bracket (x+h)*bracket x)) * weight x := by
  have ha := bracket_pos x
  have hb := bracket_pos (x+h)
  have hh : (bracket (x+h)-bracket x)^2-h^2 =
      2*(bracket x*(bracket x-bracket (x+h)) + h*x) := by
    nlinarith only [bracket_sq (x+h),bracket_sq x]
  rw [hh,slope,←bracket_sq,weight,weight]
  field_simp
  ring

theorem weight_remainder (x h : ℝ) :
    |weight (x+h) - weight x - h*(slope x * weight x)| ≤ h^2 * weight x := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (bracket_diff x h) 2
  rw [sq_abs,sq_abs] at hh
  let d := bracket (x+h)-bracket x
  have ha : 1 ≤ 2*bracket x^2 := by nlinarith only [bracket_sq x,sq_nonneg x]
  have hb : 1 ≤ bracket (x+h)*bracket x :=
    one_le_mul_of_one_le_of_one_le (bracket_one _) (bracket_one _)
  have hu : -h^2 ≤ (d^2-h^2)/(2*bracket x^2) := by
    apply (le_div_iff₀ (zero_lt_one.trans_le ha)).mpr
    nlinarith only [sq_nonneg d,mul_le_mul_of_nonneg_left ha (sq_nonneg h)]
  have hv : d^2/(bracket (x+h)*bracket x) ≤ h^2 := by
    apply (div_le_iff₀ (zero_lt_one.trans_le hb)).mpr
    exact (show d^2 ≤ h^2 from hh).trans (le_mul_of_one_le_right (sq_nonneg _) hb)
  rw [weight_identity,abs_mul,abs_of_nonneg (weight_nn x)]
  apply mul_le_mul_of_nonneg_right _ (weight_nn x)
  apply abs_le.mpr
  constructor
  · exact hu.trans (le_add_of_nonneg_right
      (div_nonneg (sq_nonneg d) (zero_le_one.trans hb)))
  · exact (add_le_of_nonpos_left
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (zero_le_one.trans ha))).trans hv

end Radial

end CircleLists.Ordered
