import EntropyIncidence.Basic

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {x a q : ℝ}

theorem power_pos_eq (hx : 0 < x) (q : ℝ) :
    x * exp ((1-q)*(-log x)) = x ^ q := by
  rw [Real.rpow_def_of_pos hx]
  calc
    _ = exp (log x) * exp ((1-q)*(-log x)) := by rw [exp_log hx]
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem unit_tangent (hx : 0 ≤ x) (hq : 0 ≤ q) :
    charge q x ≤ x * encode q 0 + (1-x) := by
  rcases eq_or_lt_of_le hx with h|hx
  · simp [← h]
  by_cases h : q = 1
  · have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hh
    simpa [h, charge, encode] using hh
  have ht : -1 ≤ x - 1 := by linarith
  have he : 1 + (x-1) = x := by ring
  simp only [charge, encode, if_neg h, ← mul_div_assoc, power_pos_eq hx, mul_zero, exp_zero,
    mul_one]
  have he' : x/(1-q)+(1-x) = (1+q*(x-1))/(1-q) := by
    have hn : 1-q ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    field_simp
    ring
  rw [he']
  rcases lt_or_gt_of_ne h with hl|hl
  · apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hl.le)
    simpa only [he] using rpow_one_add_le_one_add_mul_self ht hq hl.le
  · apply div_le_div_of_nonpos_of_le (sub_nonpos.mpr hl.le)
    simpa only [he] using one_add_mul_self_le_rpow_one_add ht hl.le

/-- One supporting line for all finite orders, including zero and one. -/
theorem charge_tangent (hx : 0 ≤ x) (ha : 0 < a) (hq : 0 ≤ q) :
    charge q x ≤ x * encode q (-log a) + (a-x) * exp ((1-q)*(-log a)) := by
  rcases eq_or_lt_of_le hx with h|hx
  · rw [← h, charge_zero, zero_mul, zero_add, sub_zero]
    exact mul_nonneg ha.le (exp_pos _).le
  have he : -log x = -log (x/a) + -log a := by
    rw [log_div hx.ne' ha.ne']; ring
  have hs := unit_tangent (div_nonneg hx.le ha.le) hq
  unfold charge at hs
  have hh := mul_le_mul_of_nonneg_left hs ha.le
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ ha.ne',
    mul_sub, mul_one, mul_div_cancel₀ _ ha.ne'] at hh
  have he' := shift q 0 (-log a)
  rw [zero_add] at he'
  rw [charge, he, shift, he']
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos ((1-q)*(-log a))).le]

end EntropyIncidence
