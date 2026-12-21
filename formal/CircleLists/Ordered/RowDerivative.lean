import CircleLists.Ordered.WindowDerivative

/-! Use the real derivative of the operator-valued multiplier, then compose with a fixed row. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Differentiates (f : ℝ → H →L[ℂ] E) (v : H →L[ℂ] E) (t : ℝ) :=
  HasDerivAt f v t

theorem quadratic_derivative {f : ℝ → E →L[ℂ] E} {v : E →L[ℂ] E} {t : ℝ}
    (h : ∀ r : ℝ, ‖f (t+r) - f t - (r : ℂ) • v‖ ≤ r^2) :
    Differentiates f v t := by
  rw [Differentiates,hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hc] with r hr
  rw [Metric.mem_ball,dist_zero_right] at hr
  change ‖f (t+r) - f t - r • v‖ ≤ c*‖r‖
  rw [←Complex.coe_smul]
  apply (h r).trans
  rw [←sq_abs,Real.norm_eq_abs,sq]
  exact mul_le_mul_of_nonneg_right hr.le (abs_nonneg r)

theorem derivative_comp {f : ℝ → E →L[ℂ] E} {v : E →L[ℂ] E} {t : ℝ}
    (h : Differentiates f v t) (A : H →L[ℂ] E) :
    Differentiates (fun r => (f r).comp A) (v.comp A) t := by
  simpa only [ContinuousLinearMap.comp_zero,add_zero] using
    Hilbert.comp_diff h (hasDerivAt_const t A)

theorem mult_derivative (f : ℝ → E →L[ℂ] E) (m : E →L[ℂ] E) (t : ℝ)
    (h : ∀ r : ℝ, ‖f (t+r) - f t - (r : ℂ) • (m.comp (f t))‖ ≤ r^2)
    (A : H →L[ℂ] E) :
    Differentiates (fun r => (f r).comp A) (m.comp ((f t).comp A)) t := by
  rw [←ContinuousLinearMap.comp_assoc]
  exact derivative_comp (quadratic_derivative (f:=f) (t:=t) h) A

variable (ν : Measure ℝ) (A : H →L[ℂ] Lp E 2 ν)

def row (a t : ℝ) := (mulOp ν (window a t)).comp A

theorem row_derivative {a : ℝ} (ha : |a| ≤ 1) (t : ℝ) :
    Differentiates (row ν A a) ((mulOp ν (speed a t)).comp (row ν A a t)) t :=
  mult_derivative (fun r => mulOp (E:=E) ν (window a r))
    (mulOp ν (speed a t)) t (operator_error ν ha t) A

end Radial

end CircleLists.Ordered
