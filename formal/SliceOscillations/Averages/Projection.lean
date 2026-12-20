import SliceOscillations.Averages.Angular
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.Prod

/-! Rotation reduction on the half circle. The measure here is unnormalized
Lebesgue measure on (0, π], so division by π is needed for probability. -/

noncomputable section
set_option maxHeartbeats 360000
namespace SliceOscillations.Averages.Projection

open MeasureTheory Measure Function Real Set Filter Topology Metric
open scoped NNReal ENNReal

open Tent

abbrev angles : Measure ℝ := volume.restrict (Ioc 0 π)

def proj (θ : ℝ) (z : ℂ) := cos θ * z.re - sin θ * z.im

theorem cont : Continuous (fun x : ℝ × ℂ => proj x.1 x.2) := by
  unfold proj
  fun_prop

theorem formula (θ : ℝ) (z : ℂ) :
    proj θ z = ‖z‖ * sin (θ + (z.arg + π/2)) := by
  rw [← add_assoc,sin_add_pi_div_two,cos_add,proj]
  linear_combination -(cos θ) * Complex.norm_mul_cos_arg z +
    (sin θ) * Complex.norm_mul_sin_arg z

theorem sub (θ : ℝ) (z w : ℂ) : proj θ (z-w) = proj θ z - proj θ w := by
  simp only [proj,Complex.sub_re,Complex.sub_im]
  ring

def avg (d : ℝ) (z : ℂ) := ∫ θ, tent d (proj θ z) ∂angles

theorem measurable_avg (d : ℝ) : Measurable (avg d) := by
  exact (((Tent.cont d).comp cont).stronglyMeasurable.integral_prod_left'
    (μ := angles)).measurable

theorem radial (d : ℝ) (z : ℂ) : avg d z = Angular.raw d ‖z‖ := by
  let s := z.arg + π/2
  have periodic : Periodic (wave d ‖z‖) π := by
    intro θ
    simp only [wave,sin_add_pi,mul_neg,tent,abs_neg]
  rw [avg,angles,← intervalIntegral.integral_of_le pi_pos.le]
  simp_rw [formula]
  change (∫ θ in 0..π, wave d ‖z‖ (θ+s)) = _
  rw [intervalIntegral.integral_comp_add_right,zero_add,add_comm π s,
    periodic.intervalIntegral_add_eq s (-(π/2)),show -(π/2)+π=π/2 by ring]
  rfl

theorem bound {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z ≠ 0) :
    |avg d z| ≤ (2*π) * ‖z‖⁻¹ := by
  have a := Angular.bound hd (norm_pos_iff.mpr hz)
  rw [Angular.mean,abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos] at a
  rw [radial]
  exact a.trans_eq (by ring)

theorem limit {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (zero : Tendsto d atTop (𝓝 0))
    {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => avg (d n) z) atTop (𝓝 (‖z‖⁻¹)) := by
  have a := (Angular.limit hd zero (norm_pos_iff.mpr hz)).mul_const π
  simp only [Angular.mean,div_mul_cancel₀ _ pi_pos.ne'] at a
  simp_rw [radial]
  exact a

end SliceOscillations.Averages.Projection
