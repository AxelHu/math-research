import PlaneGap.Law

/-! A potential for squared logarithmic differences on the positive half-line. -/

noncomputable section

namespace PlaneGap

open Real

theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x - y) / y := by
  rw [← log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

theorem log_lipschitz_sq {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (log u - log v) ^ 2 ≤ (u - v) ^ 2 := by
  have up (a b : ℝ) (h : 1 ≤ b) (hab : b ≤ a) :
      (log a - log b) ^ 2 ≤ (a - b) ^ 2 := by
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one h
    have ha : 0 < a := hb.trans_le hab
    apply sq_le_sq₀ (sub_nonneg.mpr (log_le_log hb hab)) (sub_nonneg.mpr hab) |>.2
    exact (log_tangent ha hb).trans (div_le_self (sub_nonneg.mpr hab) h)
  rcases le_total v u with h|h
  · exact up u v hv h
  · rw [sub_sq_comm, sub_sq_comm u]
    exact up v u hu h

theorem fourth_distance {u v : ℝ} (hv : 0 < v) :
    (√(√u) - √(√v)) ^ 2 ≤ (√u - √v) ^ 2 / √v := by
  have hm : √v ≤ (√(√u) + √(√v)) ^ 2 := by
    have h := (sq_le_sq₀ (sqrt_nonneg (√v))
        (add_nonneg (sqrt_nonneg (√u)) (sqrt_nonneg (√v)))).2
        (le_add_of_nonneg_left (sqrt_nonneg (√u)))
    rwa [sq_sqrt (sqrt_nonneg v)] at h
  rw [le_div_iff₀ (sqrt_pos.2 hv)]
  calc
    _ ≤ (√(√u) - √(√v)) ^ 2 * (√(√u) + √(√v)) ^ 2 :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = _ := by
      rw [← mul_pow]
      congr 1
      nlinarith [sq_sqrt (sqrt_nonneg u), sq_sqrt (sqrt_nonneg v)]

theorem log_square {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (log u - log v) ^ 2 ≤
      16 * ((u - v) / √v - 2 * (√u - √v)) := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  have hsu : 1 ≤ √(√u) := by simpa using sqrt_le_sqrt (sqrt_le_sqrt hu)
  have hsv : 1 ≤ √(√v) := by simpa using sqrt_le_sqrt (sqrt_le_sqrt hv)
  have h := (log_lipschitz_sq hsu hsv).trans (fourth_distance hv0)
  rw [log_sqrt (sqrt_nonneg u), log_sqrt (sqrt_nonneg v),
      log_sqrt hu0, log_sqrt hv0.le] at h
  have he : (√u - √v) ^ 2 / √v = (u - v) / √v - 2 * (√u - √v) := by
    have hs := (sqrt_pos.2 hv0).ne'
    field_simp
    nlinarith [sq_sqrt hu0, sq_sqrt hv0.le]
  rw [he] at h
  linarith

end PlaneGap
