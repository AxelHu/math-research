import ConditionalPowers.GPBranchCount

/-! First moment of the normalized count, including the exact tail-length factor. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountBudget

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount

def weight (n : ℕ) := ENNReal.ofReal ((125/169 : ℝ)^n)
def localBudget (v : Circle) (U : Set ℂ) (n : ℕ) (y : ℝ) :=
  weight n * (count v y U n : ℝ≥0∞)
def budget (v : Circle) (n : ℕ) (y : ℝ) := localBudget v univ n y
def tailLength (v : Circle) (n : ℕ) := volume (N (v * spin n))

theorem local_le (v : Circle) (U : Set ℂ) (n : ℕ) (y : ℝ) :
    localBudget v U n y ≤ budget v n y :=
  by
    unfold budget localBudget
    gcongr
    exact count_le v y U n

theorem real_form (v : Circle) (U : Set ℂ) (n : ℕ) (y : ℝ) :
    localBudget v U n y =
      ENNReal.ofReal ((count v y U n : ℝ) / (169/125 : ℝ)^n) := by
  rw [localBudget,weight,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    div_eq_mul_inv (count v y U n : ℝ),← inv_pow,inv_div,mul_comm]

theorem probability_factor (n : ℕ) :
    weight n = ENNReal.ofReal (scale n) * (169 : ℝ≥0∞)⁻¹^n := by
  rw [weight,scale,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by norm_num),
    div_eq_mul_inv,ENNReal.ofReal_mul (by norm_num),mul_pow,ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem indicator_sum (v : Circle) (n : ℕ) :
    budget v n = fun y => ∑ w : Word n, (Y v w).indicator (fun _ => weight n) y := by
  classical
  ext y
  have eq : hit v y univ n = Finset.univ.filter (fun w : Word n => y ∈ Y v w) := by
    ext w
    simp only [hit_iff,Finset.mem_filter,Finset.mem_univ,true_and]
  simp only [budget,localBudget,GPBranchCount.count,eq,Set.indicator,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_comm (weight n)]

theorem measurable (v : Circle) (n : ℕ) : Measurable (budget v n) := by
  rw [indicator_sum]
  exact Finset.measurable_sum _ (fun w _ => measurable_const.indicator (Y_meas v w))

theorem integrate (v : Circle) (n : ℕ) (A : Set ℝ) :
    ∫⁻ y in A, budget v n y = ∑ w : Word n, weight n * volume (Y v w ∩ A) := by
  rw [indicator_sum,lintegral_finset_sum _ (fun w _ =>
    measurable_const.indicator (Y_meas v w))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [lintegral_indicator (Y_meas v w),setLIntegral_const,Measure.restrict_apply (Y_meas v w)]

/-- Each address contributes its own projected length, even on overlaps. -/
theorem first_moment (v : Circle) (n : ℕ) : ∫⁻ y, budget v n y = tailLength v n := by
  have h := integrate v n univ
  simp only [Measure.restrict_univ,inter_univ,Y_length,Finset.sum_const,Finset.card_univ,GPWords.size,
    nsmul_eq_mul,← mul_assoc] at h
  rw [h,← ENNReal.ofReal_natCast,weight,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  have unit : ((169^n : ℕ) : ℝ) * (125/169 : ℝ)^n * radius n = 1 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,← mul_pow,radius,scale,show
      (169:ℝ)*(125/169)=125 by norm_num,mul_inv_cancel₀ (by positivity)]
  rw [unit,ENNReal.ofReal_one,one_mul]
  rfl

end ConditionalPowers.GPCountBudget
