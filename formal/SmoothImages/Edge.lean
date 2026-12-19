import SmoothImages.Resampling

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

private theorem exp_gain {L : ℝ} (hL : 0 < L) (D : ℝ) (hD : 0 ≤ D) :
    exp (L * D) * D ^ 2 ≤ 4 / L ^ 2 * exp (2 * L * D) := by
  have ha : L * D / 2 ≤ exp (L * D / 2) := by linarith [add_one_le_exp (L * D / 2)]
  have hb := pow_le_pow_left₀ (div_nonneg (mul_nonneg hL.le hD) (by norm_num)) ha 2
  rw [sq (exp _), ← exp_add, add_halves] at hb
  have hc := mul_le_mul_of_nonneg_left hb (exp_pos (L * D)).le
  rw [← exp_add, show L * D + L * D = 2 * L * D by ring] at hc
  field_simp
  rw [show L * D * 2 = 2 * L * D by ring]
  linarith

private theorem tilt_power {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (L : ℝ) :
    m * exp (2 * L * (log a - log m)) = a * (m / a) ^ (1 - 2 * L) := by
  rw [rpow_def_of_pos (div_pos hm ha), log_div hm.ne' ha.ne']
  calc
    _ = exp (log m) * exp (2 * L * (log a - log m)) := by rw [exp_log hm]
    _ = exp (log a) * exp ((log m - log a) * (1 - 2 * L)) := by
      rw [← exp_add, ← exp_add]
      congr 1
      ring
    _ = _ := by rw [exp_log ha]

/-- The cost of an edge is controlled by a power of its conditional mass.
The outgoing edge need only have mass bounded by its destination mass. -/
theorem edge_cost {L m a b : ℝ} (hL : 0 < L) (ha : 0 < a)
    (_hb : 0 < b) (hm : 0 ≤ m) (hle : m ≤ b) (H : ℝ) :
    m * upward L (-log a - H) (-log b - H) ≤
      4 / L ^ 2 * a * (m / a) ^ (1 - 2 * L) := by
  have hnon : 0 ≤ 4 / L ^ 2 * a * (m / a) ^ (1 - 2 * L) := by positivity
  rcases hm.eq_or_lt with h | h
  · rw [← h, zero_mul]
    rwa [← h] at hnon
  rw [upward, show -log b - H - (-log a - H) = log a - log b by ring]
  rcases le_total (log a - log b) 0 with hd | hd
  · rw [max_eq_right hd, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
    exact hnon
  rw [max_eq_left hd]
  have he := exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (log_le_log h hle) (log a))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL.le))
  calc
    _ ≤ m * (4 / L ^ 2 * exp (2 * L * (log a - log b))) :=
      mul_le_mul_of_nonneg_left (exp_gain hL _ hd) hm
    _ ≤ m * (4 / L ^ 2 * exp (2 * L * (log a - log m))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by positivity)) hm
    _ = 4 / L ^ 2 * (m * exp (2 * L * (log a - log m))) := by ring
    _ = _ := by rw [tilt_power h ha, mul_assoc]

end SmoothImages
