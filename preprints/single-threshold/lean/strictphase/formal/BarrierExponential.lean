import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

noncomputable section
namespace FlagRecovery.Barrier
open Finset

/-- A quadratic lower bound with only a lower cutoff on the increment.
    This avoids dependence exponential in the largest allowed block jump. -/
theorem exponential_gain {x B : ℝ} (hB : 0 ≤ B) (hx : -B ≤ x) :
    1 + x + (4 * (1 + B))⁻¹ * x^2 ≤ Real.exp x := by
  have hpos : 0 < 4 * (1 + B) := by positivity
  rcases le_total (-2 : ℝ) x with hs | hs
  · have hhalf : 0 ≤ x / 2 + 1 := by linarith
    have h := mul_self_le_mul_self hhalf (Real.add_one_le_exp (x/2))
    rw [← Real.exp_add, show x / 2 + x / 2 = x by ring] at h
    have hq : (4 * (1 + B))⁻¹ * x^2 ≤ x^2 / 4 := by
      rw [← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by linarith)
    nlinarith
  · have hq : (4 * (1 + B))⁻¹ * x^2 ≤ -x / 4 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hpos]
      nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ x+B by linarith)]
    linarith [Real.exp_pos x]

theorem gain_jump {s t θ B : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hB : 0 ≤ B) (h : t ≤ s + B) :
    Real.exp (-θ*s) *
      (1 + -θ * (t-s) + ((4 * (1+B))⁻¹ * θ^2) * (t-s)^2) ≤
       Real.exp (-θ*t) := by
  have hl : -B ≤ -θ * (t-s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ') hB]
  have hx := mul_le_mul_of_nonneg_left (exponential_gain hB hl)
    (Real.exp_pos (-θ*s)).le
  rw [← Real.exp_add, show -θ*s + -θ*(t-s) = -θ*t by ring] at hx
  convert hx using 1
  ring

end FlagRecovery.Barrier
