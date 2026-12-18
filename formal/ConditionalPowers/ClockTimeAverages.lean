import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Moving a long real-time average by a fixed clock step changes
only its two ends. This is the aperiodic Cesaro residual used by
the compact-state maximum principle. -/
noncomputable section
namespace ConditionalPowers.ClockTimeAverages
open MeasureTheory Set Filter Topology Real intervalIntegral

theorem shifted_integral_difference (f : ℝ→ℝ)
    (hf : ∀ a b,IntervalIntegrable f volume a b) (s T : ℝ) :
    (∫ x in s..T+s,f x)-(∫ x in 0..T,f x)=
      (∫ x in T..T+s,f x)-(∫ x in 0..s,f x) := by
  have e₁ := integral_add_adjacent_intervals (hf 0 s) (hf s (T+s))
  have e₂ := integral_add_adjacent_intervals (hf 0 T) (hf T (T+s))
  linarith only [e₁,e₂]

theorem shifted_average_residual_le (f : ℝ→ℝ)
    (hf : ∀ a b,IntervalIntegrable f volume a b) {C s T : ℝ}
    (hB : ∀ x,‖f x‖≤C) (hs : 0≤s) (hT : 0<T) :
    ‖( (∫ x in s..T+s,f x)-(∫ x in 0..T,f x))/T‖≤2*C*s/T := by
  have hfirst := norm_integral_le_of_norm_le_const (a:=T) (b:=T+s) (f:=f) (fun x _=>hB x)
  have hlast := norm_integral_le_of_norm_le_const (a:=0) (b:=s) (f:=f) (fun x _=>hB x)
  rw [add_sub_cancel_left,abs_of_nonneg hs] at hfirst
  rw [sub_zero,abs_of_nonneg hs] at hlast
  rw [shifted_integral_difference f hf s T,norm_div,Real.norm_of_nonneg hT.le]
  apply div_le_div_of_nonneg_right _ hT.le
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hlast).trans_eq (by ring))

theorem shifted_average_residual (f : ℝ→ℝ) (hf : ∀ a b,IntervalIntegrable f volume a b)
    {C s : ℝ} (hB : ∀ x,‖f x‖≤C) (hs : 0≤s) :
    Tendsto (fun T : ℝ=>((∫ x in s..T+s,f x)-(∫ x in 0..T,f x))/T) atTop (𝓝 0) := by
  apply squeeze_zero_norm'
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    exact shifted_average_residual_le f hf hB hs hT
  · simpa only [div_eq_mul_inv,mul_zero] using
      tendsto_inv_atTop_zero.const_mul (2*C*s)

#print axioms shifted_integral_difference
#print axioms shifted_average_residual_le
#print axioms shifted_average_residual
end ConditionalPowers.ClockTimeAverages
