import SliceOscillations.Strips.Growth

/-! Uniform real growth with the sharp first-level factor. The exponential rate is an upper bound. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Rate

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def base : ℝ := Real.exp (Real.log 36400 / 6)

def power : ℝ := Real.log base / Real.log 125

theorem pos : 0 < base := Real.exp_pos _

theorem sixth : base^6 = 36400 := by
  rw [base,← Real.exp_nat_mul]
  norm_num
  rw [show 6*(Real.log 36400/6) = Real.log 36400 by ring,Real.exp_log (by norm_num)]

theorem small : base < 6 := by
  refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
  rw [sixth]
  norm_num

theorem power_pos : 0 < power := by
  rw [power,base,Real.log_exp]
  exact div_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (Real.log_pos (by norm_num))

theorem identity : (125:ℝ)^power = base := by
  rw [Real.rpow_def_of_pos (by norm_num),power,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : 1 < (125:ℝ))).ne',Real.exp_log pos]

theorem increments (v : Circle) (y : ℝ) (n k : ℕ) :
    (count v y univ (n+k+1):ℝ) ≤ 13 * count v y univ n * base^k := by
  have b := pos
  refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ (0:ℕ)) (by positivity) ?_
  rw [mul_pow _ (base^k),← pow_mul,mul_comm k 6,pow_mul,sixth]
  exact_mod_cast Growth.sixth v y n k

theorem all (v : Circle) (y : ℝ) (n k : ℕ) :
    (count v y univ (n+k):ℝ) ≤ 13 / base * count v y univ n * base^k := by
  cases k with
  | zero =>
    rw [add_zero,pow_zero,mul_one]
    conv_lhs => rw [← one_mul (count v y univ n:ℝ)]
    exact mul_le_mul_of_nonneg_right ((one_le_div pos).mpr (by linarith [small])) (by positivity)
  | succ k =>
    rw [← Nat.add_assoc n k,pow_succ]
    refine (increments v y n k).trans_eq ?_
    have p := pos
    field_simp

theorem total (v : Circle) (y : ℝ) (k : ℕ) :
    (count v y univ k:ℝ) ≤ 13 / base * base^k := by
  have t := all v y 0 k
  rw [zero_add] at t
  have b := pos
  refine t.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact mul_le_of_le_one_right (by positivity) (by exact_mod_cast Growth.zero v y)

end SliceOscillations.Strips.Rate
