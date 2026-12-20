import ReturnEntropy.Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Chord length, mean subtraction and the phase of a near return. -/
noncomputable section
namespace ReturnEntropy

def phase (x : UnitAddCircle) : ℂ := (x.toCircle : ℂ)

theorem phase_norm (x : UnitAddCircle) : ‖phase x‖ = 1 := Circle.norm_coe _

theorem phase_continuous : Continuous phase :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem chord_at_zero (x : UnitAddCircle) :
    16 * ‖x‖ ^ 2 ≤ ‖phase x - 1‖ ^ 2 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective
    (s := AddSubgroup.zmultiples (1 : ℝ)) x
  let u := t - (round t : ℝ)
  have equal : (t : UnitAddCircle) = (u : UnitAddCircle) := by
    have h : ((round t : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round t, by rw [zsmul_eq_mul, mul_one]⟩
    unfold u
    rw [AddCircle.coe_sub, h, sub_zero]
  change 16 * ‖(t : UnitAddCircle)‖ ^ 2 ≤ ‖phase (t : UnitAddCircle) - 1‖ ^ 2
  rw [UnitAddCircle.norm_eq, equal, Complex.sq_norm, Complex.normSq_sub,
    ← Complex.sq_norm, phase_norm]
  simp only [map_one, mul_one, one_pow]
  unfold phase
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]
  have h : 2 * |u| ≤ Real.sin (Real.pi / 2 * (2 * |u|)) :=
    Real.le_sin_mul (by positivity) (by unfold u; linarith [abs_sub_round t])
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [Real.sin_sq_eq_half_sub, show 2 * (Real.pi / 2 * (2 * |u|)) =
      2 * Real.pi * |u| by ring] at hs
  have hc : Real.cos (2 * Real.pi * |u|) = Real.cos (2 * Real.pi * u) := by
    rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← abs_mul, Real.cos_abs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [hc] at hs
  change 16 * |u| ^ 2 ≤ 1 + 1 - 2 * Real.cos (2 * Real.pi * u)
  linarith

theorem chord (x y : UnitAddCircle) :
    16 * ‖x - y‖ ^ 2 ≤ ‖phase x - phase y‖ ^ 2 := by
  have h : phase (x - y) - 1 = (phase x - phase y) * ((y.toCircle)⁻¹ : Circle).val := by
    unfold phase
    rw [sub_eq_add_neg x, AddCircle.toCircle_add, AddCircle.toCircle_neg,
      Circle.coe_mul, sub_mul, ← Circle.coe_mul, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one]
  have hx := chord_at_zero (x-y)
  rwa [h, norm_mul, Circle.norm_coe, mul_one] at hx

theorem centered_chord (x y : UnitAddCircle) (z : ℂ) :
    16 * ‖x - y‖ ^ 2 ≤ 2 * ‖phase x - z‖ ^ 2 + 2 * ‖phase y - z‖ ^ 2 := by
  refine (chord x y).trans ?_
  have h := norm_sub_le (phase x - z) (phase y - z)
  rw [sub_sub_sub_cancel_right] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith [sq_nonneg (‖phase x - z‖ - ‖phase y - z‖)]

end ReturnEntropy
