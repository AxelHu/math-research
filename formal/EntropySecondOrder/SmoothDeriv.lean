import EntropySecondOrder.Smoothing

/-!
# The differential equation for the exponential average
-/

noncomputable section
open Filter Real Set
open scoped Topology

namespace EntropySecondOrder

open MeasureTheory

variable {f : ℝ → ℝ}

theorem smooth_tail (f : ℝ → ℝ) (t : ℝ) :
    smooth f t = exp (2*t) * ∫ u in Ioi t, kernel u * f u := by
  rw [← integral_indicator measurableSet_Ioi,← integral_const_mul,
    ← integral_add_left_eq_self _ t]
  unfold smooth halfLine
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with u
  simp only [indicator,mem_Ioi,lt_add_iff_pos_right]
  split
  · unfold kernel
    rw [show -2*(t+u) = -(2*t) + -2*u by ring, exp_add, exp_neg]
    field_simp
  · exact (mul_zero _).symm

theorem smooth_deriv (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ 1) (t : ℝ) :
    HasDerivAt (smooth f) (2 * (smooth f t - f t)) t := by
  let g := fun u => kernel u * f u
  have cg : Continuous g := kernel_cont.mul hc
  have ig (s : ℝ) : IntegrableOn g (Ioi s) volume := by
    have ik := (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) s).const_mul 2
    exact ik.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb)
  have he (v : ℝ) : (∫ u in Ioi v, g u) =
      (∫ u in Ioi t, g u) - ∫ u in t..v, g u := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (ig t) (ig v),sub_sub_cancel]
  have dh := intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable t t)
    cg.stronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have dt : HasDerivAt (fun v => ∫ u in Ioi v, g u) (-g t) t := by
    exact (dh.const_sub (∫ u in Ioi t, g u)).congr_of_eventuallyEq (Eventually.of_forall he)
  have d := (((hasDerivAt_id' t).const_mul 2).exp).mul dt
  rw [show smooth f = fun x => exp (2*x) * ∫ u in Ioi x, g u from funext (smooth_tail f)]
  convert d using 1
  simp only [g,kernel,neg_mul,exp_neg]
  field_simp
  ring

theorem smooth_complement {x : ℝ → ℝ} (hc : Continuous x)
    (hb : ∀ t, ‖x t‖ ≤ 1) (s : ℝ) :
    1 - smooth x s = smooth (fun t => 1-x t) s := by
  unfold smooth
  simp_rw [mul_sub,mul_one]
  rw [integral_sub kernel_int (smooth_point_int hc hb _),kernel_mass]

end EntropySecondOrder
