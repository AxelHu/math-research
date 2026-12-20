import TwoLines.Defs

/-!
# The closed square and the exponential chart

The imaginary width of the doubled square is strictly smaller than
a period of the exponential.
-/

namespace TwoLines

noncomputable section

theorem U_subset_box : U ⊆ box :=
  fun _ hz => ⟨hz.1.le, hz.2.le⟩

theorem zero_mem_U : (0 : ℂ) ∈ U := by
  simp [U]

theorem isOpen_U : IsOpen U :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem isClosed_box : IsClosed box :=
  (isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)

theorem isCompact_box : IsCompact box := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_box, isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩⟩
  intro z hz
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith [hz.1, hz.2])

theorem convex_box : Convex ℝ box := by
  have h : Convex ℝ (Set.Icc (-1 : ℝ) 1) := convex_Icc _ _
  rw [show box = (Complex.reLm ⁻¹' Set.Icc (-1) 1) ∩
        (Complex.imLm ⁻¹' Set.Icc (-1) 1) by
      ext z
      exact and_congr abs_le abs_le]
  exact (h.linear_preimage _).inter (h.linear_preimage _)

theorem convex_U : Convex ℝ U := by
  have h : Convex ℝ (Set.Ioo (-1 : ℝ) 1) := convex_Ioo _ _
  rw [show U = (Complex.reLm ⁻¹' Set.Ioo (-1) 1) ∩
        (Complex.imLm ⁻¹' Set.Ioo (-1) 1) by
      ext z
      exact and_congr abs_lt abs_lt]
  exact (h.linear_preimage _).inter (h.linear_preimage _)

theorem H_hasDerivAt (z : ℂ) : HasDerivAt H (2 * H z) z := by
  refine ((((hasDerivAt_id' z).const_mul (2 : ℂ)).cexp).const_mul
    (-Complex.I)).congr_deriv ?_
  unfold H
  ring

theorem H_continuous : Continuous H :=
  continuous_iff_continuousAt.mpr fun z => (H_hasDerivAt z).continuousAt

theorem H_ne_zero (z : ℂ) : H z ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.exp_ne_zero _)

theorem H_norm (z : ℂ) : ‖H z‖ = Real.exp (2 * z.re) := by
  rw [H, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp]
  simp [two_mul]

theorem H_norm_box {z : ℂ} (hz : z ∈ box) : ‖H z‖ < 8 := by
  rw [H_norm]
  have h : 2 * z.re ≤ 1 + 1 := by linarith [(abs_le.mp hz.1).2]
  refine (Real.exp_le_exp.mpr h).trans_lt ?_
  rw [Real.exp_add]
  nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private theorem chart_strip {z : ℂ} (hz : z ∈ box) :
    -Real.pi < (2*z).im ∧ (2*z).im ≤ Real.pi := by
  rw [two_mul, Complex.add_im]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hz.2
  constructor <;> linarith [Real.pi_gt_three]

theorem H_injOn : Set.InjOn H box := by
  intro x hx y hy h
  have he := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h
  obtain ⟨hx₁, hx₂⟩ := chart_strip hx
  obtain ⟨hy₁, hy₂⟩ := chart_strip hy
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (Complex.exp_inj_of_neg_pi_lt_of_le_pi hx₁ hx₂ hy₁ hy₂ he)

theorem H_lipschitz {x y : ℂ} (hx : x ∈ box) (hy : y ∈ box) :
    ‖H x - H y‖ ≤ 16 * ‖x - y‖ := by
  refine convex_box.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (H_hasDerivAt z).differentiableAt) ?_ hy hx
  intro z hz
  rw [(H_hasDerivAt z).deriv, norm_mul, Complex.norm_ofNat]
  linarith [H_norm_box hz]

end
end TwoLines
