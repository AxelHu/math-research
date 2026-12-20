import SliceOscillations.Strips.Rate

/-! The normalized finite samples inherit both inequalities. The density is independent of time and may vanish. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Samples

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages.Offsets Distribution.CountLaw Transfer.Graph

def q : ℝ := 125/169

def factor (k : ℕ) := 13 / Rate.base * (q * Rate.base)^k

theorem nonnegative (v : Circle) (y : ℝ) (n : ℕ) : 0 ≤ sample v y n := by
  unfold sample B density
  positivity

theorem lower (v : Circle) (y : ℝ) (n k : ℕ) :
    q^k * sample v y n ≤ sample v y (n+k) := by
  have d : 0 ≤ density v y := ENNReal.toReal_nonneg
  rw [sample,sample,← mul_div_assoc,B,B,pow_add,q,← mul_assoc,mul_comm _ ((125/169:ℝ)^n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Growth.lower v y n k)) (by positivity)) d

theorem upper (v : Circle) (y : ℝ) (n k : ℕ) :
    sample v y (n+k) ≤ factor k * sample v y n := by
  have d : 0 ≤ density v y := ENNReal.toReal_nonneg
  rw [sample,sample,← mul_div_assoc,B,B,pow_add]
  apply div_le_div_of_nonneg_right _ d
  refine (mul_le_mul_of_nonneg_left (Rate.all v y n k) (by positivity :
    (0:ℝ) ≤ (125/169)^n * (125/169)^k)).trans_eq ?_
  rw [factor,mul_pow,q]
  ring

theorem two (v : Circle) (y : ℝ) (n : ℕ) :
    sample v y (n+2) ≤ (52 * q^2) * sample v y n := by
  have d : 0 ≤ density v y := ENNReal.toReal_nonneg
  have h : (count v y univ (n+2):ℝ) ≤ (count v y univ n:ℝ)*52 := by
    exact_mod_cast TwoSteps.count_two v y n
  rw [sample,sample,← mul_div_assoc,B,B,pow_add,q]
  apply div_le_div_of_nonneg_right _ d
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ (125/169)^n * (125/169)^2)).trans_eq ?_
  ring

end SliceOscillations.Strips.Samples
