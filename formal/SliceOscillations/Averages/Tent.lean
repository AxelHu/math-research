import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The autocorrelation of a box of width d is a tent of integral one.
A sine substitution evaluates its cosine-weighted angular average exactly. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Tent

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open intervalIntegral

def tent (d x : ℝ) := max 0 (d - |x|) / d^2

theorem cont (d : ℝ) : Continuous (tent d) :=
  (continuous_const.max (continuous_const.sub continuous_id.abs)).div_const _

theorem nonneg (d x : ℝ) : 0 ≤ tent d x :=
  div_nonneg (le_max_left _ _) (sq_nonneg _)

theorem upper {d : ℝ} (hd : 0 < d) (x : ℝ) : tent d x ≤ d⁻¹ := by
  have a : max 0 (d - |x|) ≤ d := max_le hd.le (sub_le_self _ (abs_nonneg _))
  unfold tent
  refine (div_le_div_of_nonneg_right a (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

theorem half {d : ℝ} (hd : 0 < d) : (∫ x in 0..d, tent d x) = 1/2 := by
  have e : EqOn (tent d) (fun x => (d-x)/d^2) (uIcc 0 d) := by
    rw [uIcc_of_le hd.le]
    intro x hx
    unfold tent
    rw [abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr hx.2)]
  rw [integral_congr e,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (g := fun x => x) intervalIntegral.intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const,
    smul_eq_mul,integral_id]
  field_simp
  ring

theorem total {d r : ℝ} (hd : 0 < d) (hr : d ≤ r) :
    (∫ x in -r..r, tent d x) = 1 := by
  have zero : EqOn (tent d) (fun _ => 0) (uIcc d r) := by
    rw [uIcc_of_le hr]
    intro x hx
    rw [tent,max_eq_left (sub_nonpos.mpr (hx.1.trans (le_abs_self _))),zero_div]
  have pos : (∫ x in 0..r, tent d x) = 1/2 := by
    rw [← integral_add_adjacent_intervals ((cont d).intervalIntegrable 0 d)
      ((cont d).intervalIntegrable d r),half hd,integral_congr zero]
    simp
  have neg : (∫ x in -r..0, tent d x) = 1/2 := by
    have a := integral_comp_neg (a := 0) (b := r) (tent d)
    simp only [tent,abs_neg,neg_zero] at a
    exact a.symm.trans pos
  rw [← integral_add_adjacent_intervals ((cont d).intervalIntegrable (-r) 0)
    ((cont d).intervalIntegrable 0 r),neg,pos]
  norm_num

def wave (d r x : ℝ) := tent d (r * sin x)

theorem wave_cont (d r : ℝ) : Continuous (wave d r) :=
  (cont d).comp (continuous_const.mul continuous_sin)

theorem weighted {d r : ℝ} (hd : 0 < d) (hr : d ≤ r) :
    (∫ x in -(π/2)..π/2, wave d r x * cos x) = r⁻¹ := by
  have a := intervalIntegral.integral_comp_mul_deriv
    (a := -(π/2)) (b := π/2) (f := fun x => r * sin x) (f' := fun x => r * cos x)
    (fun x _ => (Real.hasDerivAt_sin x).const_mul _)
    (continuous_const.mul continuous_cos).continuousOn (cont d)
  simp only [comp_apply,Real.sin_neg,Real.sin_pi_div_two,mul_neg,mul_one,total hd hr] at a
  have mul : r * (∫ x in -(π/2)..π/2, wave d r x * cos x) = 1 := by
    rw [← intervalIntegral.integral_const_mul,← a]
    apply integral_congr
    intro x _
    dsimp only [wave]
    ring
  exact eq_inv_of_mul_eq_one_right mul

end SliceOscillations.Averages.Tent
