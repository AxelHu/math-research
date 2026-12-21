import CircleLists.Ordered.SpatialScales

/-! Real radial weights and a Lipschitz difference bound for the Japanese bracket. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

def bracket (x : ℝ) := Real.sqrt (1+x^2)

def weight (x : ℝ) := (bracket x)⁻¹

def slope (x : ℝ) := -x/(1+x^2)

theorem bracket_sq (x : ℝ) : bracket x ^ 2 = 1+x^2 :=
  Real.sq_sqrt (by positivity)

theorem bracket_one (x : ℝ) : 1 ≤ bracket x := by
  apply le_of_sq_le_sq _ (show 0 ≤ bracket x from Real.sqrt_nonneg _)
  rw [bracket_sq]
  linarith only [sq_nonneg x]

theorem bracket_pos (x : ℝ) : 0 < bracket x := zero_lt_one.trans_le (bracket_one x)

theorem bracket_abs (x : ℝ) : |x| ≤ bracket x := by
  apply le_of_sq_le_sq _ (bracket_pos _).le
  rw [bracket_sq,sq_abs]
  linarith

theorem bracket_diff (x h : ℝ) : |bracket (x+h)-bracket x| ≤ |h| := by
  have hp := add_pos (bracket_pos (x+h)) (bracket_pos x)
  apply le_of_mul_le_mul_right _ hp
  have hg : |x+h+x| ≤ bracket (x+h) + bracket x :=
    (abs_add_le _ _).trans (add_le_add (bracket_abs _) (bracket_abs _))
  calc
    _ = |(bracket (x+h)-bracket x)*(bracket (x+h)+bracket x)| := by
      rw [abs_mul,abs_of_pos hp]
    _ = |h*(x+h+x)| := by
      rw [mul_comm,←sq_sub_sq,bracket_sq,bracket_sq]
      congr 1
      ring
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hg (abs_nonneg h)

theorem weight_nn (x : ℝ) : 0 ≤ weight x := inv_nonneg.mpr (bracket_pos x).le

theorem weight_le (x : ℝ) : weight x ≤ 1 := inv_le_one_of_one_le₀ (bracket_one x)

theorem weight_sq (x : ℝ) : weight x ^ 2 = Hilbert.lorentz x := by
  rw [weight,inv_pow,bracket_sq,Hilbert.lorentz,one_div]

theorem slope_bound (x : ℝ) : |slope x| ≤ 1/2 := by
  rw [slope,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 1+x^2)]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [sq_nonneg (|x|-1),sq_abs x]

end Radial

end CircleLists.Ordered
