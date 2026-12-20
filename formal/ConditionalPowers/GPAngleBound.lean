import ConditionalPowers.GPDirectionOperator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Dimension and nullity for real angular coordinates. -/

noncomputable section
namespace ConditionalPowers.GPAngleBound
open Set Real MeasureTheory
open scoped ENNReal NNReal

theorem close (x y : ℝ) (h : dist x y ≤ 1) :
    dist x y ≤ 2 * dist (Circle.exp x) (Circle.exp y) := by
  rw [Real.dist_eq] at h ⊢
  have lower : (1/2 : ℝ) * |x-y| ≤ |sin (x-y)| := by
    apply le_trans _ (Real.mul_abs_le_abs_sin (by linarith [Real.two_le_pi] : |x-y| ≤ π/2))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_le_four])
  have upper : |sin (x-y)| ≤ ‖(Circle.exp (x-y) : ℂ) - 1‖ := by
    simpa only [Circle.coe_exp,Complex.sub_im,Complex.one_im,sub_zero,
      Complex.exp_ofReal_mul_I_im] using
      Complex.abs_im_le_norm ((Circle.exp (x-y) : ℂ) - 1)
  have eq : ‖(Circle.exp (x-y) : ℂ) - 1‖ = dist (Circle.exp x) (Circle.exp y) := by
    change _ = dist (Circle.exp x : ℂ) (Circle.exp y : ℂ)
    rw [Circle.exp_sub,Circle.coe_div,div_sub_one (Circle.exp y).coe_ne_zero,
      norm_div,Circle.norm_coe,div_one,dist_eq_norm]
  linarith

theorem dimension (E : Set Circle) : dimH (Circle.exp ⁻¹' E) ≤ dimH E :=
  GPDirectionOperator.local_inverse Circle.exp close E

theorem null {E : Set Circle} (h : dimH E = 0) :
    volume (Circle.exp ⁻¹' E) = 0 := by
  apply measure_zero_of_dimH_lt (d:=1)
  · simpa only [NNReal.coe_one,hausdorffMeasure_real] using
      (Measure.AbsolutelyContinuous.rfl : (volume : Measure ℝ) ≪ volume)
  exact (dimension E).trans_lt (by rw [h]; simp)

end ConditionalPowers.GPAngleBound
