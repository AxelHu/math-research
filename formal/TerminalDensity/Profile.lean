import TerminalDensity.Gaps
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The cumulative functions are genuine interval integrals.
All profiles can be taken to be Borel versions extended by zero. -/

open MeasureTheory Set Filter Topology
open scoped NNReal Interval
noncomputable section
namespace TerminalDensity

def prim (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, f y

@[simp] theorem prim_zero (f : ℝ → ℝ) : prim f 0 = 0 := by simp [prim]

structure Profile (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nn : ∀ x, 0 ≤ f x
  top : ∀ x, f x ≤ 1

namespace Profile
variable {f : ℝ → ℝ}

theorem om (hf : Profile f) : Profile (fun x => 1 - f x) :=
  ⟨measurable_const.sub hf.meas, fun x => sub_nonneg.mpr (hf.top x),
   fun x => sub_le_self _ (hf.nn x)⟩

theorem bound (hf : Profile f) (x : ℝ) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (hf.nn x)]
  exact hf.top x

theorem comp (hf : Profile f) {g : ℝ → ℝ} (hg : Measurable g) :
    Profile (fun x => f (g x)) := ⟨hf.meas.comp hg, fun x => hf.nn (g x), fun x => hf.top (g x)⟩

theorem ii (hf : Profile f) (x y : ℝ) : IntervalIntegrable f volume x y := by
  rw [intervalIntegrable_iff]
  exact IntegrableOn.of_bound (measure_mono uIoc_subset_uIcc |>.trans_lt
    isCompact_uIcc.measure_lt_top) hf.meas.aestronglyMeasurable 1
      (Eventually.of_forall hf.bound)

theorem diff (hf : Profile f) (x y : ℝ) : prim f y - prim f x = ∫ t in x..y, f t :=
  intervalIntegral.integral_interval_sub_left (hf.ii 0 y) (hf.ii 0 x)

theorem lip (hf : Profile f) : LipschitzWith 1 (prim f) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm, hf.diff, Real.dist_eq]
  simpa only [NNReal.coe_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
      (fun u _ => hf.bound u)

theorem cont (hf : Profile f) : Continuous (prim f) := hf.lip.continuous

theorem deriv (hf : Profile f) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᵐ x : ℝ, x ∈ Icc 0 b → HasDerivAt (prim f) (f x) x := by
  have h := (hf.ii 0 b).ae_hasDerivAt_integral
  rw [uIcc_of_le hb] at h
  filter_upwards [h] with x hx
  exact fun hxb => hx hxb 0 ⟨le_rfl, hb⟩

theorem om_diff (hf : Profile f) (x y : ℝ) :
    prim (fun z => 1 - f z) y - prim (fun z => 1 - f z) x =
      y - x - (prim f y - prim f x) := by
  rw [hf.om.diff, intervalIntegral.integral_sub intervalIntegrable_const (hf.ii x y),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, hf.diff]

end Profile

theorem mono_interval {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x : ℝ, x ∈ Ioo a b → f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  apply intervalIntegral.integral_mono_ae_restrict hab hf hg
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [h, ha, hb] with x hx hxa hxb
  exact fun hxab => hx ⟨lt_of_le_of_ne hxab.1 (Ne.symm hxa), lt_of_le_of_ne hxab.2 hxb⟩

theorem diff_le {f g : ℝ → ℝ} (hf : Profile f) (hg : Profile g) {a b : ℝ}
    (hab : a ≤ b) (h : ∀ᵐ x : ℝ, x ∈ Ioo a b → f x ≤ g x) :
    prim f b - prim f a ≤ prim g b - prim g a := by
  rw [hf.diff, hg.diff]
  exact mono_interval hab (hf.ii a b) (hg.ii a b) h

theorem left_slope {F : ℝ → ℝ} {t d r : ℝ} (hd : HasDerivAt F d t)
    (ht : 0 < t) (h : ∀ u ∈ Ico 0 t, r * (t - u) ≤ F t - F u) : r ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
    with u hut hu
  change u < t at hut
  change 0 < u at hu
  rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hut)]
  linarith [h u ⟨hu.le, hut⟩]

theorem right_slope {F : ℝ → ℝ} {t b d r : ℝ} (hd : HasDerivAt F d t)
    (ht : t < b) (h : ∀ u ∈ Ioc t b, r * (u - t) ≤ F u - F t) : r ≤ d := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with u htu hu
  change t < u at htu
  change u < b at hu
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htu)]
  exact h u ⟨htu, hu.le⟩

end TerminalDensity
