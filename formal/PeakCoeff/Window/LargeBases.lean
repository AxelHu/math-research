import PeakCoeff.Window.TailBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! As the integer base increases, the two switching series have
different scales. Their leading constants are 2π² and π. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Filter Topology

theorem contact_limit : Tendsto contact atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_div_atTop π

theorem edge_limit : Tendsto edge atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop π

theorem rate_limit : Tendsto rate atTop (𝓝 0) := by
  simpa only [rate, sub_eq_add_neg] using
    (tendsto_atTop_add_const_right (atTop : Filter ℕ) (-1:ℝ)
      tendsto_natCast_atTop_atTop).const_div_atTop 1

theorem contact_scale : Tendsto (fun s : ℕ => (s:ℝ)*contact s) atTop (𝓝 π) := by
  have h := contact_limit.const_sub π
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun s => by linarith only [contact_eq s])

theorem sinc_limit {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun s => sinc (f s)) atTop (𝓝 1) := by
  simpa only [sinc_zero] using continuous_sinc.continuousAt.tendsto.comp h

theorem first_scale : Tendsto (fun s : ℕ => (s:ℝ)^3*jumpCos s 0) atTop (𝓝 (2*π*π)) := by
  have ht := sinc_limit (contact_limit.div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hu := ((sinc_limit edge_limit).const_mul (2*π)).mul (contact_scale.mul ht)
  simp only [mul_one] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 3] with s hs
  have hp := positive hs
  have hc := contact_pos s
  have hb := edge_pos hs
  rw [first_cos hs,sinc_of_ne_zero hb.ne',sinc_of_ne_zero (by positivity : contact s/s≠0)]
  conv_lhs => lhs; lhs; rhs; rw [←edge_eq hs]
  field_simp

theorem A_scale : Tendsto (fun s : ℕ => (s:ℝ)^3*A s) atTop (𝓝 (2*π*π)) := by
  apply tendsto_of_tendsto_of_dist first_scale
  have he := ((contact_scale.pow 2).mul rate_limit).const_mul 4
  simp only [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with s hs
  have hp := positive hs
  rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(s:ℝ)^3),abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (A_tail hs) (by positivity : 0≤(s:ℝ)^3)).trans_eq ?_
  field_simp
  ring

theorem main_sine : Tendsto (fun s : ℕ => (s:ℝ)*sin (contact s)) atTop (𝓝 π) := by
  have ht := contact_scale.mul (sinc_limit contact_limit)
  rw [mul_one] at ht
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  have hp := contact_pos s
  rw [sinc_of_ne_zero hp.ne']
  field_simp

theorem B_scale : Tendsto (fun s : ℕ => (s:ℝ)*B s) atTop (𝓝 π) := by
  apply tendsto_of_tendsto_of_dist main_sine
  have he := (contact_scale.mul rate_limit).const_mul 2
  simp only [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 3] with s hs
  have hp := positive hs
  rw [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hp,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left (B_tail hs) hp.le).trans_eq ?_
  ring

end PeakWindow
