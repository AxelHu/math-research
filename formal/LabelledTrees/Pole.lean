import LabelledTrees.Population
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The normalized generating function near its pole

The input describes the gap K (1 - n a u) at a positive displacement u.
Both explicit denominators have the same limiting gap.
-/

namespace LabelledTrees

open Filter Topology

private theorem shifted_gap {a : ℝ} {u K : ℕ → ℝ} {θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hK : Tendsto K atTop atTop) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hsmall : Tendsto (fun n ↦ u n * K n ^ 2) atTop (𝓝 0))
    (hgap : Tendsto (fun n ↦ K n * (1 - n * a * u n)) atTop (𝓝 θ)) :
    Tendsto (fun n ↦ K n * (1 - n * lowerRate a (flow (n * a) (u n)) * u n))
      atTop (𝓝 θ) := by
  let d (n : ℕ) := K n * (1 - n * a * u n)
  let w (n : ℕ) := 2 * a * (u n * K n ^ 2) / d n
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div, w, d] using (hsmall.const_mul (2 * a)).div hgap hθ.ne'
  have hr := (hgap.add hw).div ((hw.div_atTop hK).const_add 1) (by norm_num)
  rw [add_zero, add_zero, div_one] at hr
  apply hr.congr'
  filter_upwards [hK.eventually (eventually_gt_atTop 0), hu, hgap.eventually_const_lt hθ]
    with n hn hnu hd
  have hbase : 0 < 1 - n * a * u n := pos_of_mul_pos_right hd hn.le
  have hp : 0 < 1 + 2 * a * (u n / (1 - n * a * u n)) := by positivity
  have he : w n = 2 * a * (u n / (1 - n * a * u n)) * K n := by
    unfold w d
    field_simp
  rw [Pi.div_apply, he, mul_div_cancel_right₀ _ hn.ne']
  unfold lowerRate flow
  field_simp
  ring

theorem pole_limit {M : ℕ} {u K : ℕ → ℝ} {θ : ℝ} (hM : 2 ≤ M) (hθ : 0 < θ)
    (hK : Tendsto K atTop atTop) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hsmall : Tendsto (fun n ↦ u n * K n ^ 2) atTop (𝓝 0))
    (hgap : Tendsto (fun n ↦ K n * (1 - n * varianceHalf M * u n)) atTop (𝓝 θ)) :
    Tendsto (fun n ↦ others M (1 / M) n (fun j ↦ (1 + u n)^(j+1)) / K n ^ 2)
      atTop (𝓝 (1 / θ ^ 2)) := by
  have hb := shifted_gap (varianceHalf_pos hM) hθ hK hu hsmall hgap
  have hu0 : Tendsto u atTop (𝓝 0) := by
    apply squeeze_zero' hu _ hsmall
    filter_upwards [hu, hK.eventually (eventually_ge_atTop 1)] with n hn hk
    exact le_mul_of_one_le_right hn (one_le_pow₀ hk)
  have hnum : Tendsto (fun n ↦ 1 + u n) atTop (𝓝 1) := by
    simpa only [add_zero] using hu0.const_add 1
  have hp : 0 < θ ^ 2 := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hnum.div (hb.pow 2) hp.ne') (hnum.div (hgap.pow 2) hp.ne')
  · filter_upwards [hu, hK.eventually (eventually_gt_atTop 0), hgap.eventually_const_lt hθ]
      with n hn hk hd
    have h1 := sub_pos.mp (pos_of_mul_pos_right hd hk.le)
    have hl := (tagged_bounds hM hn h1).1
    rw [Pi.div_apply, mul_pow, mul_comm (K n ^ 2), ← div_div]
    exact div_le_div_of_nonneg_right hl (sq_nonneg _)
  · filter_upwards [hu, hK.eventually (eventually_gt_atTop 0), hgap.eventually_const_lt hθ]
      with n hn hk hd
    have h1 := sub_pos.mp (pos_of_mul_pos_right hd hk.le)
    have hl := (tagged_bounds hM hn h1).2.1
    rw [Pi.div_apply, mul_pow, mul_comm (K n ^ 2), ← div_div]
    exact div_le_div_of_nonneg_right hl (sq_nonneg _)

end LabelledTrees
