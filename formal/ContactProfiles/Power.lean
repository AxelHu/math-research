import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar inequalities for the finite-scale sharp comparison. -/

namespace ContactProfiles

theorem slack_factor {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ L > (1 : ℝ), a * L < b := by
  have hden : 0 < a + 1 := by linarith
  refine ⟨1 + (b - a) / (a + 1), ?_, ?_⟩
  · exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) hden)
  · rw [mul_add, mul_one, ← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ hden]
    linarith

/-- The supporting tangent of a concave power, multiplied through by the
reciprocal of its slope. This is also valid for a competitor of height zero. -/
theorem tangent_scaled {x y γ C : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hγ : 0 < γ) (hγ' : γ < 1) (hC : 0 < C) :
    x ^ (1 - γ) / (C * γ) * (C * y ^ γ - C * x ^ γ) ≤ y - x := by
  have hbase : -1 ≤ y / x - 1 := by linarith [div_nonneg hy hx.le]
  have ht := rpow_one_add_le_one_add_mul_self hbase hγ.le hγ'.le
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy hx.le] at ht
  have he : 0 < x ^ γ := Real.rpow_pos_of_pos hx _
  calc
    _ = (x / γ) * (y ^ γ / x ^ γ - 1) := by
      rw [Real.rpow_sub hx, Real.rpow_one]
      field_simp
    _ ≤ (x / γ) * ((1 + γ * (y / x - 1)) - 1) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht _) (div_pos hx hγ).le
    _ = y - x := by field_simp; ring

end ContactProfiles
