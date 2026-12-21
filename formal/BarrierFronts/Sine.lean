import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The sine estimate for a translation

For a signed shift d, extend the sine interval by |d| on
each side. This avoids the need to choose a partition into
arithmetic progressions. The resulting bound has the same
quadratic coefficient and an explicit finite-width error.
-/

namespace BarrierFronts

open Real Set

noncomputable section

def angle (W d : ℝ) := π * d / (W + 2*|d|)

def mode (W d x : ℝ) := sin (π * (x + |d|) / (W + 2*|d|))

def right (W d x : ℝ) := mode W d (x+d) / mode W d x

def left (W d x : ℝ) := mode W d (x-d) / mode W d x

theorem mode_pos {W d x : ℝ} (hw : 0 < W) (hd : d ≠ 0) (hx : x ∈ Icc 0 W) :
    0 < mode W d x := by
  have ha := abs_pos.mpr hd
  have hp : 0 < x + |d| := by linarith [hx.1]
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by linarith [hx.2]) pi_pos

theorem mode_nonneg {W d x : ℝ} (hw : 0 < W)
    (hx : x ∈ Icc (-|d|) (W+|d|)) : 0 ≤ mode W d x := by
  have hp : 0 ≤ x + |d| := by linarith [hx.1]
  apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith [hx.2]) pi_pos.le

theorem weights {W d x : ℝ} (hw : 0 < W) (hd : d ≠ 0) (hx : x ∈ Icc 0 W) :
    0 ≤ right W d x ∧ 0 ≤ left W d x ∧
    right W d x + left W d x = 2 * cos (angle W d) := by
  have hp := mode_pos hw hd hx
  have hl := neg_le_abs d
  have hr := le_abs_self d
  refine ⟨div_nonneg (mode_nonneg hw ⟨by linarith [hx.1], by linarith [hx.2]⟩) hp.le,
    div_nonneg (mode_nonneg hw ⟨by linarith [hx.1], by linarith [hx.2]⟩) hp.le, ?_⟩
  rw [right,left,← add_div,div_eq_iff hp.ne']
  unfold mode angle
  rw [show π * (x+d+|d|)/(W+2*|d|) = π*(x+|d|)/(W+2*|d|) + π*d/(W+2*|d|) by ring,
      show π * (x-d+|d|)/(W+2*|d|) = π*(x+|d|)/(W+2*|d|) - π*d/(W+2*|d|) by ring,
      sin_add,sin_sub]
  ring

private theorem rational_sine {u : ℝ} (hp : 0 < u) (hu : u ≤ 1) :
    u / (1+u) ≤ sin u := by
  apply le_trans _ (sin_gt_sub_cube hp hu).le
  rw [div_le_iff₀ (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hu (sq_nonneg u)
  have h4 := mul_le_mul_of_nonneg_left hu (pow_nonneg hp.le 3)
  linarith only [h3,h4,sq_nonneg u]

/-- The loss from a shift of size at most 2U, with the exact leading
quadratic coefficient, at arbitrary positive W. -/
theorem cosine_gap {W d U : ℝ} (hw : 0 < W) (hh : |d| ≤ 2*U) :
    cos (angle W d) ≤ 1 - (π / (W+8*U))^2/2 * d^2 := by
  have hu : 0 ≤ U := by linarith [abs_nonneg d]
  by_cases hd : d = 0
  · simp [hd,angle]
  have ha := abs_pos.mpr hd
  let b := π*|d|/(W+2*|d|)/2
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ≤ 1 := by
    unfold b
    rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
    linarith [mul_lt_mul_of_pos_right pi_lt_four ha]
  have hlow : π*|d|/(2*(W+8*U)) ≤ sin b := by
    apply le_trans _ (rational_sine hb hb')
    rw [show b/(1+b) = π*|d|/(2*(W+2*|d|)+π*|d|) by
      have h : 0 < W+2*|d| := by positivity
      unfold b
      field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith [mul_lt_mul_of_pos_right pi_lt_four ha]
  have he : |angle W d| = 2*b := by
    unfold angle b
    rw [abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (by positivity : 0 < W+2*|d|)]
    ring
  rw [← cos_abs, he, cos_two_mul']
  have hl := pow_le_pow_left₀ (by positivity) hlow 2
  rw [div_pow,mul_pow,sq_abs] at hl
  rw [div_pow]
  rw [mul_pow] at hl
  have heq : π^2 / (W+8*U)^2 / 2 * d^2 =
      2 * (π^2 * d^2 / (2^2 * (W+8*U)^2)) := by
    have : 0 < W+8*U := by positivity
    field_simp
  rw [heq]
  linarith only [hl,sin_sq_add_cos_sq b]

end

end BarrierFronts
