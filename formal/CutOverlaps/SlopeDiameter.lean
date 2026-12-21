import CutOverlaps.AngleBudget

/-! A common linearized target controls the derivative in a
single fine cell. All inequalities are nonasymptotic.
The field can be real or complex. -/

noncomputable section
namespace CutOverlaps.Angles
open Phase Components Grid

theorem period_add (u L : ℕ) : period (u+L) = period u * period L := by
  rw [period,period,period,Nat.cast_add,tolerance_add]

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {B t : ℝ} {x y z w a b : 𝕜} {u L : ℕ}

theorem linear_error (target : ‖(z-y)*a-x‖ ≤ B*period (u+L))
    (second : ‖(w-y)*b-x‖ ≤ B*period (u+L))
    (cell : ‖z-w‖ ≤ 2*period (u+L)) (bound : ‖b‖ ≤ B) :
    ‖z-y‖ * ‖a-b‖ ≤ 4*B*period (u+L) := by
  have eq : (z-y)*(a-b) = ((z-y)*a-x) - ((w-y)*b-x) + (w-z)*b := by ring
  rw [←norm_mul,eq]
  refine (norm_add_le _ _).trans ?_
  have h := (norm_sub_le _ _).trans (add_le_add target second)
  rw [norm_mul,norm_sub_rev w z]
  have g := mul_le_mul cell bound (norm_nonneg b)
    (mul_nonneg (by norm_num) (period_pos _).le)
  exact (add_le_add h g).trans_eq (by ring)

theorem slope_diameter (nonneg : 0 ≤ B) (away : period u*tolerance t ≤ B*‖z-y‖)
    (error : ‖z-y‖*‖a-b‖ ≤ 4*B*period (u+L)) {c d : ℝ}
    (chart : |c-d| ≤ B*‖a-b‖) :
    |c-d| ≤ (4*B^3/tolerance t)*period L := by
  have pre := mul_le_mul away chart (abs_nonneg _) (mul_nonneg nonneg (norm_nonneg _))
  have total : period u*tolerance t*|c-d| ≤ B^2 * (4*B*period (u+L)) := by
    apply pre.trans
    rw [show B*‖z-y‖*(B*‖a-b‖) = B^2*(‖z-y‖*‖a-b‖) by ring]
    exact mul_le_mul_of_nonneg_left error (sq_nonneg _)
  rw [period_add] at total
  rw [div_mul_eq_mul_div,le_div_iff₀ (tolerance_pos t)]
  apply le_of_mul_le_mul_left _ (period_pos u)
  linarith only [total]

end CutOverlaps.Angles
