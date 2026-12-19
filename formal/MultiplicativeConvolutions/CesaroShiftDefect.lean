import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A bounded continuous-time Cesàro average almost commutes with any
fixed forward time shift, with an explicit two-endpoint defect. -/
noncomputable section
namespace MultiplicativeConvolutions.CesaroShiftDefect

open Filter MeasureTheory Set
open scoped Interval

theorem bounded_intervalIntegrable (f : ℝ→ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ t,|f t|≤M) (u v : ℝ) :
    IntervalIntegrable f volume u v := by
  rw [intervalIntegrable_iff]
  have hI : volume (uIoc u v)≠⊤ := by
    refine ne_top_of_le_ne_top (b:=volume (uIcc u v)) ?_ (measure_mono uIoc_subset_uIcc)
    exact isCompact_uIcc.measure_ne_top
  letI : IsFiniteMeasure (volume.restrict (uIoc u v)) := isFiniteMeasure_restrict.mpr hI
  exact Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun t=>hM t)

theorem interval_average_shift (f : ℝ→ℝ) (hf : Measurable f) (M : ℝ) (hM : ∀ t,|f t|≤M)
    {T b : ℝ} (hT : 0<T) (hb : 0≤b) :
    |(∫ t in 0..T,f (t+b))/T-(∫ t in 0..T,f t)/T|≤2*M*b/T := by
  have hi (u v : ℝ) := bounded_intervalIntegrable f hf M hM u v
  rw [intervalIntegral.integral_comp_add_right,zero_add,←sub_div,abs_div,abs_of_pos hT]
  apply (div_le_div_iff_of_pos_right hT).mpr
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b (T+b))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T+b))
  have he : (∫ t in b..T+b,f t)-(∫ t in 0..T,f t) =
      (∫ t in T..T+b,f t)-(∫ t in 0..b,f t) := by linarith
  rw [he]
  have h₃ : |∫ t in T..T+b,f t|≤M*b := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=T) (b:=T+b) (f:=f) (fun t _=>hM t)
    rw [show T+b-T=b by ring,abs_of_nonneg hb] at H
    exact H
  have h₄ : |∫ t in 0..b,f t|≤M*b := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=0) (b:=b) (f:=f) (fun t _=>hM t)
    simpa only [sub_zero,abs_of_nonneg hb] using H
  exact (abs_sub _ _).trans (by linarith)

end MultiplicativeConvolutions.CesaroShiftDefect
