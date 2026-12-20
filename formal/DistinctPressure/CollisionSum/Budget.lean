import DistinctPressure.CollisionSum.Layers

/-! An explicit, exponentially small total cost. This does not depend
on the number of scales or on any minimum-probability assumption. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {X V : Type*} [Fintype X] [Nonempty X] [Fintype V] [Nonempty V]

lemma penalty_le {a : ℝ} (ha : 0 ≤ a) :
    penalty V a ≤ ((Fintype.card V : ℝ) - 1) * a / log 2 := by
  have h := log_le_sub_one_of_pos (mismatch_factor_pos (A := V) ha)
  rw [add_sub_cancel_left] at h
  exact div_le_div_of_nonneg_right h (log_nonneg (by norm_num))

lemma budget_le {a R : ℝ} (ha : 0 ≤ a) (hx : (Fintype.card X : ℝ) ≤ R)
    (hv : (Fintype.card V : ℝ) ≤ R) :
    ((Fintype.card X : ℝ) - 1) * penalty V a ≤ R * R * a / log 2 := by
  have hx1 : (1 : ℝ) ≤ Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hv1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  refine (mul_le_mul_of_nonneg_left (penalty_le ha) (sub_nonneg.mpr hx1)).trans ?_
  rw [← mul_div_assoc, ← mul_assoc]
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  apply mul_le_mul_of_nonneg_right _ ha
  exact mul_le_mul (by linarith only [hx]) (by linarith only [hv])
    (sub_nonneg.mpr hv1) (by linarith only [hx, hx1])

/-- If both the source support and the label alphabet have at most M^n
points, the sum of all errors is at most 2 / (8^n log 2). -/
theorem dyadic_budget {M b : ℝ} (hM : 0 < M) (n : ℕ)
    (hb : 0 ≤ b) (hsmall : b ≤ ((M ^ 2 * 8) ^ n)⁻¹)
    (hx : (Fintype.card X : ℝ) ≤ M ^ n) (hv : (Fintype.card V : ℝ) ≤ M ^ n) :
    ((Fintype.card X : ℝ) - 1) * penalty V (2 * b) ≤
      2 * ((8 : ℝ) ^ n)⁻¹ / log 2 := by
  refine (budget_le (mul_nonneg (by norm_num) hb) hx hv).trans ?_
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsmall (by norm_num : (0 : ℝ) ≤ 2))
    (show (0 : ℝ) ≤ M ^ n * M ^ n by positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, sq]
  field_simp

end DistinctPressure.CollisionSum
