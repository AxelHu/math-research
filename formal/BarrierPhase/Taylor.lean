import BarrierPhase.Law

/-!
# Two elementary trigonometric remainders

These constants are intended to be uniform in the phase. In particular
the linear estimate below has no divisor involving sin θ near an edge.
-/

namespace BarrierPhase

open Real

private theorem sin_local {x : ℝ} (hx : |x| ≤ 1) :
    |sin x - x| ≤ |x|^3 / 4 := by
  rcases le_or_gt 0 x with h | h
  · obtain rfl | h := h.eq_or_lt
    · norm_num
    rw [abs_of_nonpos (sub_nonpos.mpr (sin_le h.le)),abs_of_pos h]
    rw [abs_of_pos h] at hx
    linarith [sin_gt_sub_cube h hx]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_sin h.le)),abs_of_neg h]
    rw [abs_of_neg h] at hx
    have hh := sin_gt_sub_cube (neg_pos.mpr h) hx
    rw [sin_neg] at hh
    linarith

theorem sin_errors (x : ℝ) :
    |sin x - x| ≤ 2 * |x|^3 ∧ |sin x - x| ≤ 2 * |x|^2 := by
  rcases le_total |x| 1 with hx | hx
  · have h := sin_local hx
    have h' : |x|^3 ≤ |x|^2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) hx
    constructor <;> linarith [show 0 ≤ |x|^3 by positivity]
  · have h : |sin x-x| ≤ 2 * |x| := by
      linarith [abs_sub (sin x) x, abs_sin_le_one x]
    have h' : |x| ≤ |x|^2 := by nlinarith
    have h'' : |x|^2 ≤ |x|^3 := pow_le_pow_right₀ hx (by decide)
    constructor <;> linarith

theorem cos_error (x : ℝ) : |cos x - (1-x^2/2)| ≤ |x|^3 := by
  have hc : cos x - (1-x^2/2) = -2 * (sin (x/2)-x/2) * (sin (x/2)+x/2) := by
    have he : cos x = 1-2*sin (x/2)^2 := by
      calc
        _ = cos (2 * (x/2)) := by congr 1; ring
        _ = _ := by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq (x/2)]
    rw [he]
    ring
  rw [hc,abs_mul,abs_mul]
  have hh : |sin (x/2)+x/2| ≤ 2 * |x/2| := by
    linarith [abs_add_le (sin (x/2)) (x/2),abs_sin_le_abs (x := x/2)]
  calc
    _ ≤ |(-2:ℝ)| * (2*|x/2|^2) * (2*|x/2|) := by
      gcongr
      exact (sin_errors _).2
    _ = _ := by rw [abs_div]; norm_num; ring

theorem phase_error (θ z : ℝ) :
    |sin (θ+z) - ((1-z^2/2) * sin θ + cos θ * z)| ≤ 3 * |z|^3 := by
  have h : sin (θ+z) - ((1-z^2/2)*sin θ + cos θ*z) =
      sin θ * (cos z - (1-z^2/2)) + cos θ * (sin z-z) := by
    rw [sin_add]
    ring
  rw [h]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (abs_sin_le_one θ) (cos_error z)
    (abs_nonneg _) zero_le_one, mul_le_mul (abs_cos_le_one θ) (sin_errors z).1
    (abs_nonneg _) zero_le_one]

end BarrierPhase
