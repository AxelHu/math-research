import MobiusOverlaps.Smooth

/-! Recover the norm of the actual Fréchet derivative from the
two-point identity. Every derivative on the open ball dilates
all directions by exactly the scale used in the pressure. -/

noncomputable section
open Set Metric Filter Topology
namespace MobiusOverlaps.Example

theorem conformal_derivative (w : List Letter) {z : Space}
    (hz : z ∈ ball (0:Space) 1) (v : Space) :
    ‖fderiv ℝ (transform w) z v‖ = dilation w z * ‖v‖ := by
  have h := ball_subset_closedBall hz
  have hd : 0 < dilation w z := scale_pos w (read_ball.mpr h)
  have slope := ((differentiable_transform w h).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have path : Tendsto (fun t : ℝ => z + t • v) (𝓝[≠] 0) (𝓝 z) := by
    have p : Continuous (fun t : ℝ => z + t • v) := by fun_prop
    simpa using (p.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have hd' := ((continuous_dilation w h).tendsto.comp path).mul_const (dilation w z)
  have ht := hd'.mul_const (‖v‖^2)
  rw [←sq_eq_sq₀ (_root_.norm_nonneg _) (mul_nonneg hd.le (_root_.norm_nonneg v)),
    mul_pow,pow_two (dilation w z)]
  refine tendsto_nhds_unique (slope.norm.pow 2) (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, path.eventually (isOpen_ball.eventually_mem hz)]
    with t ht0 ht1
  have ht' : t ≠ 0 := ht0
  dsimp only [Function.comp_apply]
  rw [norm_smul,mul_pow,←dist_eq_norm,euclidean_distance w (ball_subset_closedBall ht1) h,
    dist_eq_norm,add_sub_cancel_left,norm_smul,mul_pow,norm_inv]
  have tn := norm_ne_zero_iff.mpr ht'
  field_simp

theorem derivative_norm (w : List Letter) {z : Space}
    (hz : z ∈ ball (0:Space) 1) :
    ‖fderiv ℝ (transform w) z‖ = dilation w z := by
  have hd : 0 < dilation w z := scale_pos w (read_ball.mpr (ball_subset_closedBall hz))
  apply ContinuousLinearMap.opNorm_eq_of_bounds hd.le (fun v => (conformal_derivative w hz v).le)
  intro c _ h
  obtain ⟨v,hv⟩ := exists_ne (0:Space)
  have e := h v
  rw [conformal_derivative w hz] at e
  exact le_of_mul_le_mul_right e (_root_.norm_pos_iff.mpr hv)

theorem weight_derivative (w : List Letter) :
    weight w = sSup ((fun z => ‖fderiv ℝ (transform w) z‖) '' (chart '' attractor)) := by
  unfold weight
  rw [image_image]
  apply congrArg sSup
  refine image_congr fun x hx => ?_
  rw [derivative_norm w (inside hx),dilation,chart.symm_apply_apply]

end MobiusOverlaps.Example
