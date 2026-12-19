import PeakCoeff.Window.LargeBases
import PeakCoeff.Window.ClosedUniqueness

/-! Sharp asymptotics of the half-width, in radians. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Filter Topology

theorem ratio_scale : Tendsto (fun s : ℕ => (s:ℝ)^2*(A s/B s)) atTop (𝓝 (2*π)) := by
  have hh := A_scale.div B_scale pi_pos.ne'
  rw [mul_div_cancel_right₀ _ pi_pos.ne'] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 3] with s hs
  have hp := positive hs
  have hb := B_pos hs
  dsimp only [Pi.div_apply]
  field_simp

theorem threshold_zero : Tendsto threshold atTop (𝓝 0) := by
  have hg : Tendsto (fun s : ℕ => (s:ℝ)^2) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [eventually_ge_atTop 3] with s hs
    nlinarith [real_base hs]
  have hh : Tendsto (fun s : ℕ => A s/B s) atTop (𝓝 0) := by
    apply (ratio_scale.div_atTop hg).congr'
    filter_upwards [eventually_ge_atTop 3] with s hs
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (positive hs).ne')
  simpa only [arctan_zero] using (Real.continuous_arctan.continuousAt.tendsto.comp hh)

theorem width_asymptotic :
    Tendsto (fun s : ℕ => (s:ℝ)^2 * threshold s) atTop (𝓝 (2*π)) := by
  have hc : Tendsto (fun s => cos (threshold s)) atTop (𝓝 1) := by
    simpa only [cos_zero] using (Real.continuous_cos.continuousAt.tendsto.comp threshold_zero)
  have hu := (ratio_scale.mul hc).div (sinc_limit threshold_zero) one_ne_zero
  rw [mul_one,div_one] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 3] with s hs
  obtain ⟨hp,ht⟩ := angle_range hs
  have h₁ := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  have h₂ := cos_pos_of_mem_Ioo (x:=threshold s) (by constructor <;> linarith [pi_pos])
  have he : tan (threshold s) = A s/B s := tan_arctan _
  dsimp only [Pi.div_apply]
  rw [←he,tan_eq_sin_div_cos,sinc_of_ne_zero hp.ne']
  field_simp

end PeakWindow
