import TwoLines.Difference

/-!
# Two telescoping gauges for the fractional branch

For a distance d we use d(1+d) for the upper estimate and d/(1+d)
for the lower estimate. Each gauge incurs at most the derivative at
one prescribed endpoint, with opposite directions of comparison.
No distortion constant is multiplied once per symbol.
-/

namespace TwoLines

noncomputable section

variable {N : ℕ} [NeZero N] {w v : ℂ}

def upperGauge (d : ℝ) := d * (1+d)
def lowerGauge (d : ℝ) := d / (1+d)

omit [NeZero N] in
theorem denom_change (i : Letter N) (w v : ℂ) :
    ‖denom i w‖ - ‖denom i v‖ ≤ (1/16) * ‖w-v‖ := by
  have he : denom i w - denom i v = -(coeff i : ℂ) * (w-v) := by
    unfold denom
    ring
  apply (norm_sub_norm_le _ _).trans
  rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_coeff_le i) (norm_nonneg _)

theorem denom_gauge (i : Letter N) (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    ‖denom i w‖ * (1 + ‖T i w - T i v‖) ≤ ‖denom i v‖ * (1 + ‖w-v‖) := by
  have ha : ‖T i w - T i v‖ ≤ (1/250) * ‖w-v‖ :=
    (T_norm_sub_le i hw hv).trans (mul_le_mul_of_nonneg_right
      (by linarith [eps_le N]) (norm_nonneg _))
  have hb := mul_le_mul (denom_upper i hw) ha (norm_nonneg _) (by norm_num)
  have hc := mul_le_mul_of_nonneg_right (denom_lower i hv) (norm_nonneg (w-v))
  linarith [denom_change i w v, norm_nonneg (w-v)]

omit [NeZero N] in
theorem derivative_distance (i : Letter N) (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    ‖T i w - T i v‖ * ‖denom i v‖ = ‖dT i w‖ * ‖w-v‖ * ‖denom i w‖ := by
  rw [T_sub i hw hv, dT, norm_div, norm_mul, norm_mul, norm_div, norm_pow]
  field_simp [(denom_norm_pos i hw).ne', (denom_norm_pos i hv).ne']

theorem upperGauge_step (i : Letter N) (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    upperGauge ‖T i w - T i v‖ ≤ ‖dT i w‖ * upperGauge ‖w-v‖ := by
  apply (mul_le_mul_iff_left₀ (denom_norm_pos i hv)).mp
  calc
    upperGauge ‖T i w - T i v‖ * ‖denom i v‖ =
        ‖T i w - T i v‖ * ‖denom i v‖ * (1+‖T i w - T i v‖) := by
          unfold upperGauge
          ring
    _ = (‖dT i w‖ * ‖w-v‖) * (‖denom i w‖ * (1+‖T i w - T i v‖)) := by
          rw [derivative_distance i hw hv, mul_assoc (‖dT i w‖ * ‖w-v‖)]
    _ ≤ (‖dT i w‖ * ‖w-v‖) * (‖denom i v‖ * (1+‖w-v‖)) :=
          mul_le_mul_of_nonneg_left (denom_gauge i hw hv) (by positivity)
    _ = ‖dT i w‖ * upperGauge ‖w-v‖ * ‖denom i v‖ := by unfold upperGauge; ring

theorem lowerGauge_step (i : Letter N) (hw : ‖w‖ ≤ 8) (hv : ‖v‖ ≤ 8) :
    ‖dT i w‖ * lowerGauge ‖w-v‖ ≤ lowerGauge ‖T i w - T i v‖ := by
  rw [lowerGauge, lowerGauge, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_iff_left₀ (denom_norm_pos i hv)).mp
  have h := denom_gauge i hv hw
  rw [norm_sub_rev v w, norm_sub_rev (T i v) (T i w)] at h
  calc
    ‖dT i w‖ * ‖w-v‖ * (1+‖T i w - T i v‖) * ‖denom i v‖ =
        (‖dT i w‖ * ‖w-v‖) * (‖denom i v‖ * (1+‖T i w - T i v‖)) := by ring
    _ ≤ (‖dT i w‖ * ‖w-v‖) * (‖denom i w‖ * (1+‖w-v‖)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
    _ = ‖T i w - T i v‖ * (1+‖w-v‖) * ‖denom i v‖ := by
          rw [← mul_assoc (‖dT i w‖ * ‖w-v‖), ← derivative_distance i hw hv]
          ring

end
end TwoLines
