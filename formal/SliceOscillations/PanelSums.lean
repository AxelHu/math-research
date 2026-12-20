import SliceOscillations.RepresentativeCells

/-! Exact evaluation of the empirical integral of a cylinder function.
The count of coarser hits is independent of all representatives. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.PanelSums

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity

open RepresentativeCells

variable {v : Circle} {y : ℝ} {n k : ℕ}

def realCount (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :=
  (localBudget v U n y).toReal

def evaluate (v : Circle) (y : ℝ) {n : ℕ} (x : Word n → ℂ) (φ : ℂ → ℝ) :=
  (125/169 : ℝ)^n * ∑ a ∈ hit v y univ n, φ (x a)

theorem count_formula (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    realCount v y U n = (125/169 : ℝ)^n * (hit v y U n).card := by
  unfold realCount localBudget weight GPBranchCount.count
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_natCast]

theorem eval_one (v : Circle) (y : ℝ) (x : Word n → ℂ) :
    evaluate v y x (fun _ => 1) = realCount v y univ n := by
  simp only [count_formula,evaluate,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem eval_panel {x : Word n → ℂ} (hx : Representatives v y x)
    (kn : k ≤ n) (b : Word k → ℝ) :
    evaluate v y x (panelValue b) =
      ∑ w, realCount v y (cell w) n * b w := by
  classical
  unfold evaluate panelValue
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Set.indicator,← Finset.sum_filter,filtered hx kn,
    Finset.sum_const,nsmul_eq_mul,count_formula,mul_assoc]

theorem all_counts (v : Circle) (y : ℝ) (kn : k ≤ n) :
    ∑ w : Word k, realCount v y (cell w) n = realCount v y univ n := by
  obtain ⟨x,hx⟩ := exists_representatives v y n
  have h : evaluate v y x (panelValue (fun _ : Word k => 1)) = evaluate v y x (fun _ => 1) := by
    unfold evaluate
    refine congrArg ((125/169 : ℝ)^n * ·) (Finset.sum_congr rfl fun a ha => ?_)
    obtain ⟨w,hw⟩ := covers k (hx a ha).1.1
    exact value_of_mem hw _
  rw [eval_panel hx kn,eval_one] at h
  simpa only [mul_one] using h

theorem error {x : Word n → ℂ} (hx : Representatives v y x) (kn : k ≤ n)
    {φ : ℂ → ℝ} (b : Word k → ℝ) {δ : ℝ}
    (close : ∀ z ∈ slice v y, |φ z - panelValue b z| ≤ δ) :
    |evaluate v y x φ - ∑ w, realCount v y (cell w) n * b w| ≤
      realCount v y univ n * δ := by
  rw [← eval_panel hx kn,evaluate,evaluate,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (125/169 : ℝ)^n),count_formula,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have h := Finset.sum_le_sum (s := hit v y univ n) fun a ha => close (x a) (hx a ha).1
  simpa only [Finset.sum_const,nsmul_eq_mul] using h

end SliceOscillations.PanelSums
