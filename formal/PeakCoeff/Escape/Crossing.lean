import PeakCoeff.Escape.Improvement

/-! Comparison of actual finite periodic averages. Reducing to the
finite path formula makes continuity in the phase immediate. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real Set Filter Topology

def compareAt (s r : ℕ) (δ : ℝ) :=
  (↑(r+2:ℕ):ℝ)*reward s δ (fixed s r) - (r:ℝ)*reward s δ (fixed s (r+2))

variable {s r : ℕ} (hs : 3≤s)
include hs

theorem continuous_reward (hr : Odd r) :
    Continuous (fun δ => reward s δ (fixed s r)) := by
  have he : (fun δ => reward s δ (fixed s r)) =
      fun δ => total δ r (path s (fixed s r))-(r:ℝ)*mean s δ := by
    funext δ
    rw [block_sum hs δ _ hr,fixed_eq hs hr.pos,add_sub_cancel_right]
  rw [he]
  unfold total observable mean
  fun_prop

theorem continuous_compare (hr : Odd r) : Continuous (compareAt s r) :=
  (continuous_const.mul (continuous_reward hs hr)).sub
    (continuous_const.mul (continuous_reward hs (hr.add_even (by decide : Even 2))))

theorem fixed_ratio (hr : 0<r) : (s:ℝ)^2*fixed s (r+2)<fixed s r := by
  have hw := lighter hs r
  have ht := sub_pos.mpr (weight_lt hs hr)
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) (contact_pos s)) (weight_pos hs r)
  rw [fixed,fixed,←mul_div_assoc,mul_left_comm,consecutive_weight hs]
  exact div_lt_div_of_pos_left hp ht (by linarith only [hw])

theorem critical_sign (hr : 0<r)
    (hy : argument s (threshold s) (fixed s r)∈smallArc s) :
    compareAt s r (threshold s)<0 := by
  have hx : argument s (threshold s) 0∈smallArc s := by
    simpa only [argument,zero_div,sub_zero,center] using center_mem hs
  have h₁ := steep hs hx hy (fixed_positive hs hr)
  rw [at_contact hs, sub_zero] at h₁
  have h₂ := displacement_improvement hs hx hy (u:=fixed s (r+2)) (v:=0)
    (by simpa using fixed_positive hs (show 0<r+2 by omega)) (by simpa using fixed_ratio hs hr)
  rw [at_contact hs,add_zero,zero_add] at h₂
  unfold compareAt
  push_cast
  linarith only [h₁,mul_pos (factor_pos hs) (fixed_positive hs hr),
    mul_lt_mul_of_pos_left h₂ (by positivity : (0:ℝ)<r)]

theorem vanishing_weight :
    Tendsto (weight s) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (positive hs).le)
    (inv_lt_one_of_one_lt₀ (large hs))

theorem vanishing_fixed :
    Tendsto (fixed s) atTop (𝓝 0) := by
  have h := vanishing_weight hs
  simpa only [mul_zero,sub_zero,zero_div] using
    ((h.const_mul (2*contact s)).div (h.const_sub 1) (by norm_num : (1:ℝ)-0≠0))

theorem vanishing_scaled :
    Tendsto (fun r : ℕ => (r:ℝ)*fixed s r) atTop (𝓝 0) := by
  have hp := tendsto_self_mul_const_pow_of_lt_one (inv_nonneg.mpr (positive hs).le)
    (inv_lt_one_of_one_lt₀ (large hs))
  have h := (hp.const_mul (2*contact s)).div ((vanishing_weight hs).const_sub 1)
    (by norm_num : (1:ℝ)-0≠0)
  simp only [mul_zero,sub_zero,zero_div] at h
  refine h.congr fun n => ?_
  rw [Pi.div_apply]
  unfold fixed weight
  ring

end PeakEscape
