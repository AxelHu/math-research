import ConformalFibres.AllScales

/-! Geometric summation for the posterior tail and recovery of the next
radius with a point-dependent positive density factor. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {M B r C S : ℝ≥0∞} {t : ℝ≥0}

theorem power_sum {u : ℝ} (hC : C ≠ ∞) (h : B * (M⁻¹) ^ u < 1) :
    (∑' j : ℕ, (C * B ^ j) * (M ^ j)⁻¹ ^ u) ≠ ∞ := by
  have heq (j : ℕ) : (C * B ^ j) * (M ^ j)⁻¹ ^ u =
      C * (B * (M⁻¹) ^ u) ^ j := by
    rw [mul_assoc, ENNReal.inv_pow, ← ENNReal.rpow_natCast_mul, mul_comm (j : ℝ),
      ENNReal.rpow_mul_natCast, mul_pow]
  simp_rw [heq]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h).ne')

theorem next_scale_budget (hr : 0 < r) (hr' : r < 1) (hcost : M * S < r ^ (t : ℝ))
    {b : ℝ≥0∞} (hb : b ≠ 0) :
    ∀ᶠ n : ℕ in atTop, M ^ n * S ^ n ≤ b * (r ^ (n + 1)) ^ (t : ℝ) := by
  have hpos : 0 < r ^ (t : ℝ) := ENNReal.rpow_pos_of_nonneg hr t.coe_nonneg
  have hfin : r ^ (t : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg t.coe_nonneg (hr'.trans ENNReal.one_lt_top).ne
  have hratio : (M * S) / r ^ (t : ℝ) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl hpos.ne') (Or.inl hfin), one_mul]
    exact hcost
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hratio
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.mul_pos hb hpos.ne'))] with n hn
  have hn' : (M * S) ^ n / (r ^ (t : ℝ)) ^ n < b * r ^ (t : ℝ) := by
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow, ← mul_pow, ← ENNReal.div_eq_inv_mul]
    exact hn
  have hlo := (ENNReal.div_le_iff (ENNReal.pow_ne_zero hpos.ne' n)
    (ENNReal.pow_ne_top hfin)).mp hn'.le
  rw [← mul_pow, ← ENNReal.rpow_natCast_mul, mul_comm ((↑(n + 1 : ℕ)) : ℝ),
    ENNReal.rpow_mul_natCast, pow_succ', ← mul_assoc]
  exact hlo

theorem rates_for_exponents {D a s u : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hu : 0 < u) (ha : D < a) (ht : (t : ℝ) < s - a) :
    r ^ (-D * u) * ((r ^ (-a))⁻¹) ^ u < 1 ∧
      r ^ (-a) * r ^ s < r ^ (t : ℝ) := by
  have hfin := (hr'.trans ENNReal.one_lt_top).ne
  constructor
  · rw [← ENNReal.rpow_neg, neg_neg, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_add _ _ hr.ne' hfin]
    have hp : 0 < -D * u + a * u := by
      rw [← add_mul, neg_add_eq_sub]
      exact mul_pos (sub_pos.mpr ha) hu
    simpa only [ENNReal.rpow_zero] using
      ENNReal.rpow_lt_rpow_of_exponent_gt hr hr' hp
  · rw [← ENNReal.rpow_add _ _ hr.ne' hfin, neg_add_eq_sub]
    exact ENNReal.rpow_lt_rpow_of_exponent_gt hr hr' ht

end ConformalFibres
