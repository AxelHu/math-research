import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The exponential averaging measure and its median
-/

noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology

namespace EntropySecondOrder

abbrev halfLine : Measure ℝ := volume.restrict (Ioi (0:ℝ))

def kernel (u : ℝ) := 2 * exp (-2*u)

def mid : ℝ := log 2 / 2

theorem kernel_cont : Continuous kernel := by unfold kernel; fun_prop

theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u :=
  mul_nonneg (by norm_num) (exp_pos _).le

theorem kernel_int : Integrable kernel halfLine :=
  (integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ) < 0) 0).const_mul 2

theorem kernel_mass : ∫ u, kernel u ∂halfLine = 1 := by
  unfold kernel halfLine
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num),mul_zero,exp_zero]
  norm_num

theorem mid_pos : 0 < mid := half_pos (log_pos (by norm_num))

private def tailCost (u : ℝ) := (mid - u - 1/2) * exp (-2*u)

private theorem tailCost_deriv (u : ℝ) :
    HasDerivAt tailCost (kernel u * (u-mid)) u := by
  have h := (((hasDerivAt_id' u).const_sub mid).sub_const (1/2)).mul
    (((hasDerivAt_id' u).const_mul (-2)).exp)
  convert h using 1
  unfold kernel
  ring

private theorem tailCost_zero : Tendsto tailCost atTop (𝓝 0) := by
  have hu : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h₁ := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu)
  have h₂ := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  have h := (h₁.const_mul (mid-1/2)).sub (h₂.const_mul (1/2))
  rw [mul_zero,mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with x
  simp only [Function.comp_apply, pow_one, tailCost,neg_mul]
  ring

private theorem median_tail_deriv (u : ℝ) (hu : u ∈ Ici mid) :
    HasDerivAt tailCost (kernel u * |u-mid|) u := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  exact tailCost_deriv u

private theorem median_tail_int : IntegrableOn (fun u => kernel u * |u-mid|) (Ioi mid) :=
  integrableOn_Ioi_deriv_of_nonneg' median_tail_deriv
    (fun u _ => mul_nonneg (kernel_nonneg u) (abs_nonneg _)) tailCost_zero

theorem median_integrable : Integrable (fun u => kernel u * |u-mid|) halfLine := by
  have hc : Continuous (fun u => kernel u * |u-mid|) :=
    kernel_cont.mul (continuous_id'.sub continuous_const).abs
  change IntegrableOn _ (Ioi (0:ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi mid_pos.le]
  exact hc.integrableOn_Ioc.union median_tail_int

theorem median_cost : ∫ u, kernel u * |u-mid| ∂halfLine = mid := by
  have hf : Continuous (fun u => kernel u * |u-mid|) :=
    kernel_cont.mul (continuous_id'.sub continuous_const).abs
  have hh : ∫ u in (0:ℝ)..mid, kernel u * |u-mid| = -tailCost mid - -tailCost 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => -tailCost u) _ (hf.intervalIntegrable _ _)
    intro u hu
    rw [uIcc_of_le mid_pos.le] at hu
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2),mul_neg]
    exact (tailCost_deriv u).neg
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' median_tail_deriv
    median_tail_int tailCost_zero
  have he : exp (-2*mid) = 1/2 := by
    rw [show -2*mid = -log 2 by unfold mid;ring,exp_neg,exp_log (by norm_num),one_div]
  unfold halfLine
  rw [← Ioc_union_Ioi_eq_Ioi mid_pos.le, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hf.integrableOn_Ioc median_tail_int,
      ← intervalIntegral.integral_of_le mid_pos.le, hh, ht]
  unfold tailCost
  rw [he,mul_zero,exp_zero]
  ring

end EntropySecondOrder
