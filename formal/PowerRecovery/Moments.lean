import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite element of the symmetric family in the coordinate
y = |2x-1|. Index zero corresponds to the first, quadratic element. -/

noncomputable section
namespace PowerRecovery

open MeasureTheory

def degree (m : ℕ) := 2*m+2

def param (m : ℕ) : ℝ := (degree m : ℝ)+1

def component (m : ℕ) (y : ℝ) : ℝ :=
  param m / (degree m : ℝ) * (1-y^degree m)

def moment (z : ℝ) (f : ℝ → ℝ) : ℝ := ∫ y in (0 : ℝ)..1, y^z * f y

def response (a z : ℝ) : ℝ := a/(a+z)

theorem degree_pos (m : ℕ) : 0 < degree m := by
  unfold degree
  omega

theorem param_pos (m : ℕ) : 0 < param m :=
  add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one

theorem component_continuous (m : ℕ) : Continuous (component m) :=
  continuous_const.mul (continuous_const.sub (continuous_id.pow _))

theorem power_integral {z : ℝ} (hz : 0 ≤ z) :
    (∫ y in (0 : ℝ)..1, y^z) = 1/(z+1) := by
  have h : 0 < z+1 := by linarith
  rw [integral_rpow (Or.inl (by linarith : -1 < z)), Real.one_rpow, Real.zero_rpow h.ne', sub_zero]

theorem response_moment (m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (1+z) * moment z (component m) = response (param m) z := by
  have hm : (0 : ℝ) < degree m := Nat.cast_pos.mpr (degree_pos m)
  have he : moment z (component m) =
      param m / (degree m : ℝ) * ∫ y in (0 : ℝ)..1, (y^z - y^(z+degree m)) := by
    rw [moment, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    have h0 := (Set.uIcc_of_le (show (0 : ℝ) ≤ 1 from zero_le_one) ▸ hy :
      y ∈ Set.Icc (0 : ℝ) 1)
    simp only [component, Real.rpow_add_of_nonneg h0.1 hz hm.le, Real.rpow_natCast]
    ring
  rw [he, intervalIntegral.integral_sub, power_integral hz,
    power_integral (add_nonneg hz hm.le)]
  · unfold response param
    field_simp
    ring
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem component_integral (m : ℕ) :
    (∫ y in (0 : ℝ)..1, component m y) = 1 := by
  have h := response_moment m le_rfl
  simpa [moment, response, (param_pos m).ne'] using h

end PowerRecovery
