import SliceOscillations.Certified.Products
import SliceOscillations.Certified.Check

/-! The complete integer certificate gives an exponential rate of 15/4. Its dimension exponent is strictly less than 11/40. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Exponent

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def lam : ℝ := 15/4

def power : ℝ := Real.log lam / Real.log 125

theorem pos : 0 < lam := by norm_num [lam]

theorem power_pos : 0 < power :=
  div_pos (Real.log_pos (by norm_num [lam])) (Real.log_pos (by norm_num))

theorem identity : (125:ℝ)^power = lam := by
  rw [Real.rpow_def_of_pos (by norm_num),power,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : 1 < (125:ℝ))).ne',Real.exp_log pos]

theorem strict : power < 11/40 := by
  have h : lam^40 < (125:ℝ)^11 := by norm_num [lam]
  have t := Real.log_lt_log (pow_pos pos 40) h
  rw [Real.log_pow,Real.log_pow] at t
  norm_num at t
  rw [power,div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem growth (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k) * 4^k ≤ 10 * count v y U n * 15^k :=
  Products.count_all Products.original Check.accepted v y U n k

theorem refine (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ 10 * count v y U n * lam^k := by
  rw [lam,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast growth v y U n k

theorem bound (v : Circle) (y : ℝ) (k : ℕ) :
    (count v y univ k:ℝ) ≤ 10 * lam^k := by
  have b := pos
  have t := Exponent.refine v y univ 0 k
  rw [zero_add] at t
  exact t.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (by exact_mod_cast Growth.zero v y)) (by positivity))

def better : ℝ := 14999985/4000000

def dim : ℝ := Real.log better / Real.log 125

theorem positive : 0 < better := by norm_num [better]

theorem dim_pos : 0 < dim :=
  div_pos (Real.log_pos (by norm_num [better])) (Real.log_pos (by norm_num))

theorem improved : dim < power :=
  div_lt_div_of_pos_right (Real.log_lt_log positive (by norm_num [better,lam]))
    (Real.log_pos (by norm_num))

theorem precise : (125:ℝ)^dim = better := by
  rw [Real.rpow_def_of_pos (by norm_num),dim,
    mul_div_cancel₀ _ (Real.log_pos (by norm_num : 1 < (125:ℝ))).ne',Real.exp_log positive]

theorem strict_growth (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    count v y U (n+k) * 4000000^k ≤ 11 * count v y U n * 14999985^k :=
  Products.count_all Products.adjusted Check.accepted v y U n k

theorem strict_refine (v : Circle) (y : ℝ) (U : Set ℂ) (n k : ℕ) :
    (count v y U (n+k):ℝ) ≤ 11 * count v y U n * better^k := by
  rw [better,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast strict_growth v y U n k

end SliceOscillations.Certified.Exponent
