import EntropyIncidence.Moving

noncomputable section

namespace EntropyIncidence

open scoped Classical
open Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A shifted exponential, with its continuous order-one value. -/
def slope (q v : ℝ) : ℝ := encode q v - encode q 0

def tilt (q p : ℝ) : ℝ := exp ((1-q)*(-log p))

variable {q x y : ℝ}

theorem slope_formula (h : q ≠ 1) (y : ℝ) :
    slope q y = (exp ((1-q)*y)-1)/(1-q) := by
  simp only [slope, encode, if_neg h, mul_zero, exp_zero, sub_div]

theorem slope_strict (q : ℝ) : StrictMono (slope q) :=
  fun _ _ h => sub_lt_sub_right ((encode_strict q) h) _

theorem slope_shift (q x y : ℝ) :
    slope q (x+y) = slope q x * exp ((1-q)*y) + slope q y := by
  by_cases h : q = 1
  · simp [h, slope, encode]
  simp only [slope_formula h, mul_add, exp_add]
  ring

theorem slope_lower (hq : q ≤ 1) (y : ℝ) : y ≤ slope q y := by
  rcases eq_or_lt_of_le hq with h|h
  · simp [h, slope, encode]
  rw [slope_formula h.ne, le_div_iff₀ (sub_pos.mpr h)]
  linarith only [add_one_le_exp ((1-q)*y)]

theorem slope_upper (hq : q ≤ 1) (y : ℝ) :
    slope q y ≤ y * exp ((1-q)*y) := by
  have hs := slope_shift q (-y) y
  rw [neg_add_cancel, show slope q 0 = 0 by simp [slope]] at hs
  linarith only [hs, mul_le_mul_of_nonneg_right (slope_lower hq (-y)) (exp_pos ((1-q)*y)).le]

theorem slope_cap (hq : 0 ≤ q) (y : ℝ) : slope q y ≤ exp y - 1 := by
  have h := unit_tangent (exp_pos (-y)).le hq
  rw [charge, log_exp, neg_neg, exp_neg] at h
  have ht := mul_le_mul_of_nonneg_left h (exp_pos y).le
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (exp_pos y).ne', one_mul, ← mul_assoc,
    mul_inv_cancel₀ (exp_pos y).ne', one_mul, mul_sub, mul_one, mul_inv_cancel₀ (exp_pos y).ne'] at ht
  unfold slope
  linarith only [ht]

theorem algebraic_tail (hq : 0 ≤ q) (hq' : q ≤ 1) (x v : ℝ) :
    slope q v ≤ exp (v-x) + x * exp ((1-q)*v) := by
  have hs := slope_shift q x (v-x)
  rw [show x+(v-x) = v by ring] at hs
  have hh := mul_le_mul_of_nonneg_right (slope_upper hq' x) (exp_pos ((1-q)*(v-x))).le
  rw [mul_assoc x, ← exp_add, ← mul_add, show x+(v-x) = v by ring] at hh
  linarith only [hs, hh, slope_cap hq (v-x)]

end EntropyIncidence
